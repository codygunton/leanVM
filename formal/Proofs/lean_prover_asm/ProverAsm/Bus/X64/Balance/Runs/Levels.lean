module

public import ProverAsm.Bus.X64.Balance.Runs.LevelSyms
public import ProverAsm.Bus.X64.Balance.Runs.Keep
public import ProverAsm.Bus.X64.Balance.Bounded
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Heavy

/-!
# The levels' buffers in `leaf::prove_balance` (directives 1195 to 1584)

`levels_step`: from the sides' blocks (`AtBlocks`) to the nine levels with their buffers (`AtLevels`), or a refused allocation. `alloc_step` is one of the nine allocations; `LevInv` is the state between two of them.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Stages
open ProverAsm.Contract.Bus.Callees (SlotsAt)
open ProverAsm.Bus.X64.Balance.Decompose (push pull count)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Protocol.Compile

public section

/-! ## The sizes -/

/-- **A side has fewer than `2^40` leaves.** -/
theorem lenOf_lt {c : Call} [Kraken.Labels] (hE : AtEntry c) (s : BusState) {l : Nat} (hl : l < 3) : lenOf c.a s l < 2 ^ 40 := by
  have hb := sides_small hE.call.inputs.bounded
  have key : ∀ (bs : List ProverAsm.Model.Bus.Balance.Block) (r), bs ∈ [(sidesOf c.a.L).1, (sidesOf c.a.L).2.1, (sidesOf c.a.L).2.2] →
      ProverAsm.Model.Bus.Leaves.sideLen (bs.map ProverAsm.Model.Bus.Leaves.ofBalanceBlock, r) < 2 ^ 40 := fun bs r hbs ↦ by
    obtain ⟨h1, h2⟩ := hb bs hbs
    have h3 := sum_pow_le bs h1
    have h4 : bs.length * 2 ^ 30 ≤ 67 * 2 ^ 30 := Nat.mul_le_mul_right _ h2
    unfold ProverAsm.Model.Bus.Leaves.sideLen
    split
    · decide
    · rw [List.map_map]
      exact Nat.lt_of_le_of_lt (Nat.le_trans h3 h4) (by decide)
  match l, hl with
  | 0, _ => exact key (push c.a) _ (List.mem_cons_self)
  | 1, _ => exact key (pull c.a) _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | 2, _ => exact key (count c.a) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem levelAt0 (a : BalanceArgs) (s : BusState) {k : Nat} (hk : k < 3) (l : Nat) : levelAt (levels0 a s) k l = Array.replicate (numN k (lenOf a s l)) none := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem levCap0 (a : BalanceArgs) (s : BusState) {k : Nat} (hk : k < 3) (l : Nat) : levCap (levels0 a s) k l = capN k (lenOf a s l) := by
  rw [levCap, levelAt0 a s hk, Array.size_replicate]
  rfl

/-! ## One allocation -/

section
variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {s0 st : MachineState} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {Sr : Nat}

/-- **Held blocks in another order.** -/
theorem Body.perm {own' : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData} (h : Body c σ' lines own δ m) (hp : own'.Perm own) : Body c σ' lines own' δ m :=
  ⟨{ h.call with
      old := fun b hb ↦ h.call.old b (hp.mem_iff.mp hb)
      offLines := fun b hb ↦ h.call.offLines b (hp.mem_iff.mp hb)
      own := ⟨fun b hb ↦ h.call.own.live b (hp.mem_iff.mp hb), (hp.pairwise_iff fun hab ↦ hab.symm).mpr h.call.own.apart, fun b hb ↦ h.call.own.stack b (hp.mem_iff.mp hb)⟩ }, h.hole⟩

omit [Host] in
theorem levLim_frame : frameLim 2456 levLim = true := by decide

omit [Host] in
theorem frameOk_iff {lf : Leaf} (h : frameOk lf = true) : lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ writesWithin lf.S levLim = true := by
  simp only [frameOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- **The buffer `v` of allocation `j`**, and the state where it is known. -/
def Got (k : Nat) (c : Call) (g : Nat → BitVec 64) (own : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (j : Nat) (st st' : MachineState) : Prop :=
  ∃ v σ'', Here k c (put g (21 + j) v) (got j) st' ∧ v ≠ 0 ∧ v.toNat % 8 = 0 ∧ Body c σ'' lines (vb 24 (v, capN (j / 3) (g (18 + j % 3)).toNat) ++ own) 0 st'.data ∧
    Stay c (frOf levLim) ((balancePs c.m0, 288) :: own) st.data st'.data

theorem alloc_step (hE : AtEntry c) (hp : Placed balanceCode k) (hj' : ∃ calls, leafJobAllocs calls) (hal : RustAllocSpec c.rt Sr) (hSr : Sr + (2456 + 8) ≤ c.S) {j : Nat} (hj : j < 9)
    (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hL : ∀ l < 3, (g (18 + l)).toNat < 2 ^ 40) (hH : Here k c g (src j) st) (hb : Body c σ' lines own 0 st.data) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ (Got k c g own lines j st st' ∧ Reaches s0 st')) st := by
  have hS : 2456 + 8 ≤ c.S := by omega
  have hk3 : j / 3 < 3 := by omega
  have hl3 : j % 3 < 3 := Nat.mod_lt _ (by decide)
  have oS := one_src j hj
  have oB := one_back j hj
  have oG := one_got j hj
  obtain ⟨r1, r2, r3⟩ := src_ret j hj
  obtain ⟨lv, hw, hlv⟩ := leavesOk_run (walk_src j hj)
  have hsz := size_eval (env := (src j).envAt k g st.data) (hL _ hl3) hk3
  refine hH.walk hE hb hS hp hw oS hg (allOf_of_forall fun lf hlf ↦ ?_) hr (allOf_of_forall fun lf hlf st1 hl hr1 ↦ ?_)
  · have := hlv lf hlf
    simp only [Bool.or_eq_true] at this
    rcases this with (h | h) | h
    · simp only [skipLf, edgeWith, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1.1]
      trivial
    · simp only [callLf, callTo, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1.1.1.1, ← r1]
      rfl
    · simp only [overLf, Bool.and_eq_true] at h
      have h' := h.2
      split at h'
      · rename_i hst
        rw [hst]
        trivial
      · cases h'
  have := hlv lf hlf
  simp only [Bool.or_eq_true] at this
  rcases this with (h | h) | h
  · -- The size is `0`.
    simp only [skipLf, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨h4, h5⟩ := frameOk_iff h3
    have h0 := tested_eval h2 hl.2.1
    have h0 : (sizeS (j / 3) (j % 3)).eval ((src j).envAt k g st.data) = 0 := by simpa using h0
    have hcap : capN (j / 3) (g (18 + j % 3)).toNat = 0 := by
      rw [h0] at hsz
      have hsz : 0 = 24 * capN (j / 3) (g (18 + j % 3)).toNat := hsz
      omega
    obtain ⟨b1, b2, b3⟩ := hb.leaf hE hS oS hg hl (o := 8) (δ := 0) h4 rfl h5 levLim_frame
    refine .done _ (.inr ⟨⟨_, σ', Here.edgeWith oS oG hg (by omega) hl h1, by simp only [Sym.eval]; decide, by simp only [Sym.eval]; decide, ?_, b2, hb.same_off hE b3⟩, hr1⟩)
    rw [hcap]
    exact b1
  · -- The call.
    simp only [callLf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h0 := tested_eval h2 hl.2.1
    have h0 : (sizeS (j / 3) (j % 3)).eval ((src j).envAt k g st.data) ≠ 0 := by simpa using h0
    have hpos : 0 < 24 * capN (j / 3) (g (18 + j % 3)).toNat := by
      refine Nat.pos_of_ne_zero fun hx ↦ h0 (BitVec.eq_of_toNat_eq ?_)
      rw [hsz]
      exact hx
    refine rust_alloc_step hj' hal hE hSr hb oS oB hg (by omega) hl hr1 h5 levLim_frame h1 h3 h4 hsz hpos r2 r3 fun σ'' st2 g1 g2 g3 g4 g5 ↦ ?_
    have hbody : ∃ own', Body c σ'' lines own' 0 st2.data := g5.elim (fun q ↦ ⟨_, q.2.1⟩) fun q ↦ ⟨_, q.2.2.2⟩
    obtain ⟨own', hb2⟩ := hbody
    obtain ⟨lv', hw', hlv'⟩ := leavesOk_run (walk_back j hj)
    have hg2 : put g (21 + j) (reg st2.data .rax) 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := (put_lt (by omega)).trans hg
    have hv : (Sym.var (21 + j)).eval ((back j).envAt k (put g (21 + j) (reg st2.data .rax)) st2.data) = reg st2.data .rax := by
      simp only [Sym.eval]
      exact put_same
    refine g1.walk hE hb2 hS hp hw' oB hg2 (allOf_of_forall fun lf' hlf' ↦ ?_) (.refl st2) (allOf_of_forall fun lf' hlf' st3 hl' hr3 ↦ ?_)
    · have := hlv' lf' hlf'
      simp only [Bool.or_eq_true] at this
      rcases this with h | h
      · simp only [newLf, edgeTo, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1.1.1]
        trivial
      · simp only [nullLf, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1]
        rfl
    have := hlv' lf' hlf'
    simp only [Bool.or_eq_true] at this
    rcases this with h | h
    · simp only [newLf, Bool.and_eq_true] at h
      obtain ⟨⟨k1, k2⟩, k3⟩ := h
      obtain ⟨k4, k5⟩ := frameOk_iff k3
      have k0 := tested_eval k2 hl'.2.1
      rw [hv] at k0
      have k0 : reg st2.data .rax ≠ 0 := by simpa using k0
      rcases g5 with g5 | ⟨-, a1, -, a2⟩
      · exact absurd g5.1 k0
      obtain ⟨b1, b2, b3⟩ := a2.leaf hE hS oB hg2 hl' (o := 8) (δ := 0) k4 rfl k5 levLim_frame
      refine .done _ (.inr ⟨⟨_, σ'', Here.edge oB oG hg2 (by omega) (fun _ _ ↦ rfl) hl' k1, k0, a1, ?_, (g2.trans b2).mono (by decide), g3.trans (a2.same_off hE b3 |>.sub fun b hx ↦ ?_)⟩, g4.trans hr3⟩)
      · rw [vb, ite_eq_right (by show ¬ capN _ _ = 0; omega)]
        exact b1
      · exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    · simp only [nullLf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨k1, k2⟩, k3⟩ := h
      have k0 := tested_eval k2 hl'.2.1
      rw [hv] at k0
      have k0 : reg st2.data .rax = 0 := by simpa using k0
      rcases g5 with g5 | g5
      · have hstop := hl'.2.2
        rw [k1] at hstop
        refine .done _ (.inl (g5.2.2 st3 hr3 (.inl ⟨hstop.1, ?_⟩)))
        rw [leaf_reg hl' k3]
        simp only [Sym.eval]
        decide
      · exact absurd k0 g5.1
  · exact (over_false hj (hL _ hl3) h hl.2.1).elim

/-! ## The nine -/

/-- The first `j` buffers, the last one first; `N l` is the number of leaves of side `l`. -/
def news (N : Nat → Nat) (g : Nat → BitVec 64) : Nat → List (BitVec 64 × Nat)
  | 0 => []
  | j + 1 => vb 24 (g (21 + j), capN (j / 3) (N (j % 3))) ++ news N g j

omit [Host] in
theorem news_congr {N : Nat → Nat} {g g' : Nat → BitVec 64} : ∀ j, (∀ i < 21 + j, g' i = g i) → news N g' j = news N g j
  | 0, _ => rfl
  | j + 1, h => by rw [news, news, h _ (by omega), news_congr j fun i hi ↦ h i (by omega)]

/-- **Between two allocations**: `j` buffers are there. `g0` are the ghosts of the start, `own0` the blocks held there, `st0` the state. -/
structure LevInv (k : Nat) (c : Call) (g0 : Nat → BitVec 64) (N : Nat → Nat) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (st0 : MachineState) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  here : Here k c g (src j) st
  low : ∀ i < 21, g i = g0 i
  ptr : ∀ i < j, g (21 + i) ≠ 0 ∧ (g (21 + i)).toNat % 8 = 0
  body : ∃ σ'', Body c σ'' lines (news N g j ++ own0) 0 st.data
  stay : Stay c (frOf levLim) ((balancePs c.m0, 288) :: own0) st0.data st.data

/-- **All nine allocations.** -/
theorem nine_steps {N : Nat → Nat} {g0 : Nat → BitVec 64} (hE : AtEntry c) (hp : Placed balanceCode k) (hj' : ∃ calls, leafJobAllocs calls) (hal : RustAllocSpec c.rt Sr) (hSr : Sr + (2456 + 8) ≤ c.S)
    (hg : g0 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hN : ∀ l < 3, (g0 (18 + l)).toNat = N l ∧ N l < 2 ^ 40) (hH : Here k c g0 (src 0) st) (hb : Body c σ' lines own 0 st.data) (hr : Reaches s0 st) :
    ∀ j ≤ 9, Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ ((∃ g, LevInv k c g0 N own lines st j g st') ∧ Reaches s0 st')) st
  | 0, _ => .done _ (.inr ⟨⟨g0, hH, fun _ _ ↦ rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), ⟨σ', hb⟩, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩, hr⟩)
  | j + 1, hj => by
    refine (nine_steps hE hp hj' hal hSr hg hN hH hb hr j (by omega)).bind fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨⟨g, h1⟩, hr1⟩
    · exact .done _ (.inl h1)
    obtain ⟨σ1, hb1⟩ := h1.body
    have hgN : ∀ l < 3, (g (18 + l)).toNat = N l := fun l hl ↦ by rw [h1.low _ (by omega)]; exact (hN l hl).1
    refine (alloc_step hE hp hj' hal hSr (by omega) ((h1.low _ (by decide)).trans hg) (fun l hl ↦ by rw [hgN l hl]; exact (hN l hl).2) h1.here hb1 hr1).mono fun st2 h2 ↦ ?_
    refine h2.imp_right fun ⟨⟨v, σ2, a1, a2, a3, a4, a5⟩, hr2⟩ ↦ ⟨⟨put g (21 + j) v, a1, fun i hi ↦ (put_lt (by omega)).trans (h1.low i hi), fun i hi ↦ ?_, ⟨σ2, ?_⟩, ?_⟩, hr2⟩
    · by_cases he : i = j
      · subst he
        rw [put_same]
        exact ⟨a2, a3⟩
      · rw [put_lt (by omega)]
        exact h1.ptr i (by omega)
    · rw [news, put_same, news_congr j fun i hi ↦ put_lt hi, ← hgN _ (Nat.mod_lt _ (by decide)), List.append_assoc]
      exact a4
    · refine ⟨(h1.stay.fr.trans a5.fr).mono (by decide), h1.stay.own.trans (a5.own.sub fun b hx ↦ ?_)⟩
      exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)

/-! ## The stretch -/

variable {F : Fix} {B : Blk} {s : BusState} {sp : Sponge}

/-- The ghosts at directive 1195. -/
def levG (c : Call) (B : Blk) (s : BusState) (i : Nat) : BitVec 64 :=
  if i = 17 then rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) else if i = 15 then BitVec.ofNat 64 (lbsOf c.a s).length else if i = 16 then B.buf.1 else BitVec.ofNat 64 (lenOf c.a s (i - 18))

theorem here_start (hpc : st.pc = Host.addrOf (k + 1195)) (h : AtBlocks c F B s sp σ' lines st.data) : Here k c (levG c B s) (src 0) st := by
  have hof : ∀ {o v : Nat}, FW c st.data o v → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by
    have : _ < 2 ^ 64 := h.2 ▸ wordOf_lt_pow _ _ 8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  have hl : ∀ l < 3, WordAt st.data.dmem (slot c.m0 2456 (1112 + 8 * l)) 8 (levG c B s (18 + l)).toNat := fun l hl ↦ by
    have := h.blocks.lens l hl
    have e : levG c B s (18 + l) = BitVec.ofNat 64 (lenOf c.a s l) := by
      unfold levG
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [e, hof this]
    exact this
  have hn : WordAt st.data.dmem (slot c.m0 2456 16) 8 (levG c B s 15).toNat := by
    have := h.nBlocks
    rw [show levG c B s 15 = BitVec.ofNat 64 (lbsOf c.a s).length from rfl, hof this]
    exact this
  have hp : WordAt st.data.dmem (slot c.m0 2456 656) 8 (levG c B s 16).toNat := by
    obtain ⟨⟨-, -, hu, -⟩, -⟩ := h.blocks.blocks.1
    rw [bf_off] at hu
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt hu
  refine ⟨hpc, fun p hp' ↦ ?_, fun w hw ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine h.base.body.call.rsp.trans ((ptr_slot (one_src 0 (by decide)) rfl 0).trans ?_).symm
    simp [slot]
  · have hw : w ∈ levW0 := hw
    simp only [levW0, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · simp only [lvL, Sym.eval]; exact hl 0 (by decide)
    · simp only [lvL, Sym.eval]; exact hl 1 (by decide)
    · simp only [lvL, Sym.eval]; exact hl 2 (by decide)
    · simp only [Sym.eval]; exact hn
    · simp only [Sym.eval]; exact hp

/-- The buffer of level `k` of side `l`. -/
def levV (g : Nat → BitVec 64) : Lev := fun k l ↦ g (21 + (3 * k + l))

omit [Host] in
/-- The nine buffers are the levels' blocks. -/
theorem news_perm (a : BalanceArgs) (s : BusState) (g : Nat → BitVec 64) : (news (lenOf a s) g 9).Perm (levBlocks (levV g) (levels0 a s)) := by
  have e : ∀ k < 3, ∀ l, vb 24 (levV g k l, levCap (levels0 a s) k l) = vb 24 (levV g k l, capN k (lenOf a s l)) := fun k hk l ↦ by rw [levCap0 a s hk]
  have h : levBlocks (levV g) (levels0 a s) = (List.range 3).flatMap fun k ↦ (List.range 3).flatMap fun l ↦ vb 24 (levV g k l, capN k (lenOf a s l)) := by
    unfold levBlocks
    refine List.flatMap_congr fun k hk ↦ ?_
    exact List.flatMap_congr fun l _ ↦ e k (List.mem_range.mp hk) l
  rw [h, show List.range 3 = [0, 1, 2] from rfl]
  refine List.perm_iff_count.mpr fun b ↦ ?_
  simp only [news, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, levV]
  norm_num
  omega

/-- **A `Vec` of a level**, from its three words. -/
theorem levels_at {g : Nat → BitVec 64} {σ'' : RtState} {ownA : List (BitVec 64 × Nat)} (hE : AtEntry c) (hH : Here k c g levEnd st) (hN : ∀ l < 3, (g (18 + l)).toNat = lenOf c.a s l)
    (hptr : ∀ i < 9, g (21 + i) ≠ 0 ∧ (g (21 + i)).toNat % 8 = 0) (hb : Body c σ'' lines ownA 0 st.data) (ho : ∀ b ∈ levBlocks (levV g) (levels0 c.a s), b ∈ ownA) : LevelsOk c (levV g) (levels0 c.a s) st.data := fun κ hκ l hl ↦ by
  have hx : ((levEnd.envAt k g st.data).vars (18 + l)).toNat < 2 ^ 40 := by
    show (g (18 + l)).toNat < _
    rw [hN l hl]
    exact lenOf_lt hE s hl
  have hg : ((levEnd.envAt k g st.data).vars (18 + l)).toNat = lenOf c.a s l := hN l hl
  have hc := cap_eval hx hκ
  have hn := len_eval hx hκ
  rw [hg] at hc hn
  have hcn := numN_cap κ (lenOf c.a s l)
  have hlt := lenOf_lt hE s hl
  have hw : ∀ w ∈ vecW (levOff κ + 24 * l) κ l, UsizeAt st.data.dmem (bf c.m0 (w.off - 8)) (w.v.eval (levEnd.envAt k g st.data)).toNat := fun w h ↦ by
    have hm : w ∈ levEnd.words := List.mem_append_right _ (List.mem_flatMap.mpr ⟨κ, List.mem_range.mpr hκ, List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, h⟩⟩)
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt (hH.words _ hm) (BitVec.isLt _)
  have w1 : UsizeAt st.data.dmem (bf c.m0 (levOff κ + 24 * l)) ((capS κ l).eval (levEnd.envAt k g st.data)).toNat := hw _ List.mem_cons_self
  have w2 : UsizeAt st.data.dmem (bf c.m0 (levOff κ + 24 * l + 8)) (levV g κ l).toNat := by
    have := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Sym.eval] at this
    exact this
  have w3 : UsizeAt st.data.dmem (bf c.m0 (levOff κ + 24 * l + 16)) ((lenS κ l).eval (levEnd.envAt k g st.data)).toNat := hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [hc] at w1
  rw [hn] at w3
  obtain ⟨p1, p2⟩ := hptr (3 * κ + l) (by omega)
  have hsz : (levelAt (levels0 c.a s) κ l).size = numN κ (lenOf c.a s l) := by rw [levelAt0 _ _ hκ, Array.size_replicate]
  refine ⟨⟨⟨_, w1, ?_, ?_, ?_, by omega, p1, p2⟩, ?_⟩, ?_⟩
  · rw [bf_off]; exact w2
  · rw [bf_off, hsz]; exact w3
  · rw [hsz]; exact hcn.1
  · rw [levCap0 _ _ hκ]; exact w1
  · refine ⟨?_, ?_, fun i hi v hv ↦ ?_⟩
    · rw [hsz]
      by_cases h0 : capN κ (lenOf c.a s l) = 0
      · rw [show numN κ (lenOf c.a s l) = 0 by omega]
        exact Nat.le_of_lt (BitVec.isLt _)
      · have hm := ho (levV g κ l, 24 * capN κ (lenOf c.a s l)) (List.mem_flatMap.mpr ⟨κ, List.mem_range.mpr hκ, List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, by
          rw [levCap0 _ _ hκ, vb, ite_eq_right h0]; exact List.mem_singleton_self _⟩⟩)
        have h1 := (ProverAsm.Whir.Open.own_live hb.call hm).2.1
        unfold NoWrap at h1 ⊢
        simp only at h1
        omega
    · rw [hsz]
      intro i hi
      have h0 : capN κ (lenOf c.a s l) ≠ 0 := by omega
      have hm := ho (levV g κ l, 24 * capN κ (lenOf c.a s l)) (List.mem_flatMap.mpr ⟨κ, List.mem_range.mpr hκ, List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, by
          rw [levCap0 _ _ hκ, vb, ite_eq_right h0]; exact List.mem_singleton_self _⟩⟩)
      exact (ProverAsm.Whir.Open.own_live hb.call hm).1 i (by simp only; omega)
    · simp [levelAt0 _ _ hκ] at hv

/-- **`__rust_alloc`'s contract**, from the placed code and the library's. -/
theorem rustAlloc_of {rt : Runtime} {S0 Sw offS : Nat} {tb cell : BitVec 64} (hB : BusCalls rt S0 Sw tb cell offS) : RustAllocSpec rt (S0 + 16) := by
  obtain ⟨-, -, -, -, -, -, hmal, -, -, hpm, -⟩ := hB.contracts.1
  obtain ⟨_, hk⟩ := hB.list (ProverX64V3Clmul.Isa.RustcRustAlloc.entryLabel, ProverX64V3Clmul.Isa.RustcRustAlloc.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 42) rfl⟩)
  exact ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hk (hmal.up (by omega)) hpm (Nat.le_refl _)

/-- **From the sides' blocks to the levels' buffers** (directives 1195 to 1584), or a refused allocation. `s0` is the entry of `prove_balance`, `k` its code's place. -/
theorem levels_step {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtBlocks c F B s sp σ' lines st.data)
    (hpc : st.pc = Host.addrOf (k + 1195)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 1584) ∧ ∃ V σ'', AtLevels c F B V s sp σ'' lines st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hal := rustAlloc_of hB
  have hN : ∀ l < 3, (levG c B s (18 + l)).toNat = lenOf c.a s l ∧ lenOf c.a s l < 2 ^ 40 := fun l hl ↦ by
    have hlt := lenOf_lt hE s hl
    unfold levG
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, BitVec.toNat_ofNat]
    exact ⟨Nat.mod_eq_of_lt (by omega), hlt⟩
  refine (nine_steps (N := lenOf c.a s) (g0 := levG c B s) hE hp (leafJob_allocs hB.list) hal (by omega) rfl hN (here_start hpc h) h.base.body hr 9 (Nat.le_refl _)).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨⟨g, h1⟩, hr1⟩
  · exact .done _ (.inr h1)
  obtain ⟨σ1, hb1⟩ := h1.body
  have hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := h1.low _ (by decide)
  obtain ⟨lv, hw, hlv⟩ := leavesOk_run walk_end
  have oG := one_got 8 (by decide)
  refine Here.walk (A := got 8) h1.here hE hb1 (by omega) hp hw oG hg (allOf_of_forall fun lf hlf ↦ ?_) hr1 (allOf_of_forall fun lf hlf st2 hl _ ↦ ?_)
  · have := hlv lf hlf
    simp only [edgeTo, Bool.and_eq_true, beq_iff_eq] at this
    rw [this.1.1.1]
    trivial
  have := hlv lf hlf
  simp only [Bool.and_eq_true] at this
  obtain ⟨h4, h5⟩ := frameOk_iff this.2
  have hH : Here k c g levEnd st2 := Here.edge oG one_end hg (by decide) (fun _ _ ↦ rfl) hl this.1
  obtain ⟨b1, b2, b3⟩ := hb1.leaf hE (by omega) oG hg hl (o := 8) (δ := 0) h4 rfl h5 levLim_frame
  -- The held blocks, in the order of the cut.
  have hperm : (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks (levV g) (levels0 c.a s))).Perm (news (lenOf c.a s) g 9 ++ (c.a.ps.heap.blocks ++ F.blocks c.a ++ B.blocks c.a s)) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.trans ((news_perm c.a s g).symm.append_right _)
  have hb2 := b1.perm hperm
  have hs : Stay c (frOf levLim) ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ B.blocks c.a s)) st.data st2.data :=
    ⟨(h1.stay.fr.trans b2).mono (by decide), h1.stay.own.trans ((hb1.same_off hE b3).sub fun b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx))⟩
  have hin := h.base.body.inputs_same hE hb2
  have g15 : g 15 = BitVec.ofNat 64 (lbsOf c.a s).length := h1.low _ (by decide)
  have g16 : g 16 = B.buf.1 := h1.low _ (by decide)
  have hlen : 88 * (lbsOf c.a s).length < 2 ^ 64 := by
    obtain ⟨a1, a2, -⟩ := h.blocks.blocks
    have a3 := a1.le
    obtain ⟨⟨-, -, -, -, -, -, a4, -⟩, -⟩ := a1
    have a5 : 0 < B.buf.1.toNat := Nat.pos_of_ne_zero fun h0 ↦ a4 (BitVec.eq_of_toNat_eq h0)
    unfold NoWrap at a2
    omega
  have hm : BinOp.apply .mul .W64 (g 15) (BitVec.ofNat 64 88) = BitVec.ofNat 64 (88 * (lbsOf c.a s).length) := by
    rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, g15, ← BitVec.ofNat_mul, Nat.mul_comm]
  refine .done _ (.inl ⟨hH.pc, levV g, σ1, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · exact h.base.keep hE hb2 ⟨hs.fr, hs.own.sub fun b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)⟩ (by decide)
  · exact h.blocks.keep hE hs hin (fun b hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)) (by decide)
  · exact levels_at hE hH (fun l hl ↦ by rw [h1.low _ (by omega)]; exact (hN l hl).1) h1.ptr hb2 fun b hx ↦ List.mem_append_right _ (List.mem_append_right _ hx)
  · refine (hH.regs (.r12, .var 16) (List.mem_cons_of_mem _ List.mem_cons_self)).trans ?_
    simp only [Sym.eval]
    exact g16
  · refine (hH.regs (.r13, .bin .add .W64 (.var 16) (.bin .mul .W64 (.var 15) (.lit 88))) (by simp [levEnd, levTmpl])).trans ?_
    simp only [Sym.eval]
    show BinOp.apply .add .W64 (g 16) (BinOp.apply .mul .W64 (g 15) (BitVec.ofNat 64 88)) = _
    rw [hm, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, g16]
  · have := hH.regs (.rax, .bin .mul .W64 (.var 15) (.lit 88)) (by simp [levEnd, levTmpl])
    rw [this]
    simp only [Sym.eval]
    show (BinOp.apply .mul .W64 (g 15) (BitVec.ofNat 64 88)).toNat = _
    rw [hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]

#guard_axioms levels_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
