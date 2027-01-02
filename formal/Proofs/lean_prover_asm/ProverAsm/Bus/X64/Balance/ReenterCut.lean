module

public import ProverAsm.Bus.X64.Balance.Reenter
public import ProverAsm.Bus.X64.Balance.Decompose.Head
public import ProverAsm.Bus.X64.Balance.Forms.Facts
import ProverAsm.Heavy

/-!
# A cut of `leaf::prove_balance` as a cut of its re-entry

- `cutG`: the ghosts of a walk's cut, read off the memory: each word of the cut's list gives its own ghost.
- `Body.atCut`, `Body.at2`: the state at a cut of `CutState.lean` is at the walks' cut `C`, over the present memory as the entry (`Body.enter`).
- `frame_same`: the words that two such cuts share are the same bytes of the frame.
- `Body.same`: a byte of the `ProverState` or of a held block that the stretch does not write stays.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Forms (XGhost Below)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- Where the list `W` has the ghost `j`. -/
def ghostAt (W : List Write) (j : Nat) : Option Nat := (W.find? fun w ↦ decide (w.v = .var j)).map (·.off)

/-- The words `W` are in the frame below the pushed registers, eight bytes each, and a ghost is in one place. -/
def framed (W : List Write) : Bool := W.all fun w ↦ w.r == 0 && w.n == 8 && decide (w.off + 8 ≤ 2416) && match w.v with
  | .var j => decide (31 ≤ j) && ghostAt W j == some w.off
  | _ => true

/-- **The ghosts at a cut with the words `W`**: those of an entry at `m1`, and for each ghost of `W` its word in the memory. -/
def cutG [Kraken.Labels] (W : List Write) (m1 : MachineData) (j : Nat) : BitVec 64 :=
  match ghostAt W j with
  | some o => word m1.dmem (rspOf m1 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o)
  | none => startG m1 j

/-- A value that two cuts with the same ghosts (`XGhost`) have alike. -/
def shared : Sym → Bool
  | .lit _ | .label _ => true
  | .var j => decide (j < 78 ∧ j ≠ 34 ∧ j ≠ 35 ∧ j ≠ 36)
  | .ptr r _ => decide (r < 7)
  | _ => false

/-- Each byte of the frame and of the stack arguments that is in no range of `L` is in a shared word of `W`. -/
def frameChk (L : List (Nat × Nat)) (W : List Write) : Bool := (List.range 2528).all fun i ↦ (L.any fun r ↦ decide (r.1 ≤ i) && decide (i < r.2)) ||
  W.any fun w ↦ w.r == 0 && shared w.v && decide (w.off ≤ i + 8) && decide (i + 8 < w.off + w.n)

end

public section

theorem cutG_low [Kraken.Labels] {W : List Write} (h : framed W = true) {m1 : MachineData} {j : Nat} (hj : j < 31) : cutG W m1 j = startG m1 j := by
  have : ghostAt W j = none := by
    unfold ghostAt
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro w hw he
    have := List.all_eq_true.mp h w hw
    rw [of_decide_eq_true he] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  unfold cutG
  rw [this]

theorem cutG_base [Kraken.Labels] {W : List Write} (h : framed W = true) {m1 : MachineData} : cutG W m1 17 = rspOf m1 - BitVec.ofNat 64 fsz :=
  (cutG_low h (by decide)).trans (startG_low (by decide))

theorem cutG_result [Kraken.Labels] {W : List Write} (h : framed W = true) {m1 : MachineData} : cutG W m1 5 = reg m1 .rdi := (cutG_low h (by decide)).trans ((startG_low (by decide)).trans (fixedG_reg m1 fsz .rdi))

theorem cutG_args [Kraken.Labels] {W : List Write} (h : framed W = true) {m1 : MachineData} : ArgsG (cutG W m1) m1 := fun _ hk ↦ cutG_low h (by omega)

section
variable [Kraken.Labels] {c : Call} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m m' : MachineData} {q : BitVec 64}

/-- **A byte that the body may write and the stretch does not** is the same: what changed since the cut was the runtime's, was not in use, or is in `W`. -/
theorem Body.same (hE : AtEntry c) (h : Body c σ' lines own 0 m) (hS : 48 ≤ c.S) {W : BitVec 64 → Prop} (hc : ∀ q, m'.dmem.get? q ≠ m.dmem.get? q → σ'.own q ∨ m.dmem.get? q = none ∨ W q)
    (hq : Mine c.S (balancePs c.m0) own c.m0 q) (hW : ¬ W q) : m'.dmem.get? q = m.dmem.get? q := Classical.byContradiction fun hne ↦ by
  rcases hc q hne with h1 | h1 | h1
  · exact (h.call.mine hE.home hS hq).2.1 (.inl h1)
  · exact not_none_of_some (h.mine_map hE hq) (Option.isNone_iff_eq_none.mpr h1)
  · exact hW h1

omit [Kraken.Labels] in
/-- A byte below the pushed registers is on the stack. -/
theorem below_stk (hq : Below c.S c.m0 q) : scratchRet c.m0 c.S q := Nat.lt_of_lt_of_le hq (by omega)

/-- The `ProverState` and the held blocks across a stretch that writes below the pushed registers alone. -/
theorem Body.still (hE : AtEntry c) (h : Body c σ' lines own 0 m) (hS : 48 ≤ c.S) (hc : ∀ q, m'.dmem.get? q ≠ m.dmem.get? q → σ'.own q ∨ m.dmem.get? q = none ∨ Below c.S c.m0 q) :
    (∀ q, InRange (balancePs c.m0) 288 q → m'.dmem.get? q = m.dmem.get? q) ∧ OwnSame own m.dmem m'.dmem :=
  ⟨fun _ hq ↦ h.same hE hS hc (.inr (.inl hq)) fun hb ↦ hE.home.stk_blocks (below_stk hb) ⟨_, List.mem_cons_self, hq⟩,
    fun b hb _ hq ↦ h.same hE hS hc (.inr (.inr ⟨b, hb, hq⟩)) fun hb' ↦ h.call.own_stk hE.home hb hq (below_stk hb')⟩

end

section
variable [Host] {k : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {st : MachineState} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8}

omit [Host] in
theorem toNat_word (x : BitVec 64) (i : Nat) : UInt8.ofNat (x.toNat / 256 ^ i) = Sym.byteOf x i := by rw [Sym.byteOf, Nat.pow_mul]

/-- RSP at a cut of the body, as the walks' cuts have it. -/
theorem Body.rsp_at (h : Body c σ' lines own 0 st.data) {C : Cut2} {g : Nat → BitVec 64} (hrs : C.rs = rsF) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) : reg st.data .rsp = (Sym.ptr 0 8).eval (C.envAt k g st.data) := by
  have hb0 : (C.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    show ((C.regions g)[0]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrs]
    exact h17
  show rspOf st.data = (C.envAt k g st.data).base 0 + BitVec.ofInt 64 8
  rw [hb0, h.call.rsp]
  show rspOf c.m0 - BitVec.ofNat 64 2456 = rspOf c.m0 - BitVec.ofNat 64 2464 + 8#64
  bv_omega

/-- **The state at a cut of the body is at the walks' cut `C`** with the ghosts `g`, the entry's below 31. The cut's regions are the start's and its words `baseW` and `W`, which the memory has (`hv`); the runtime is counted as `σ1` (`Counts`). -/
theorem Body.atCut (hE : AtEntry c) (h : Body c σ' lines own 0 st.data) (hs : Sent c pv sp bytes σ' st.data) {R : List (BitVec 64 × Nat)} {σ1 : RtState} (hC : Counts (psBlocks c pv) R own σ' σ1) (hS : fsz ≤ c.S) {C : Cut2} {g : Nat → BitVec 64}
    (hg : ∀ j < 31, g j = startG (here c.m0 st.data) j) {W : List Write} (hW : ∀ w ∈ W, w.r = 0 ∧ w.n = 8)
    (hpc : st.pc = Host.addrOf (k + C.i)) (hrs : C.rs = rsF) (hlab : C.labels = labsF) (hregs : ∀ p ∈ C.regs, reg st.data p.1 = p.2.eval (C.envAt k g st.data)) (hwords : C.words = baseW ++ W) (hborn : C.born = []) (hal : C.aliases = [])
    (hvr : C.vregs = []) (hbd : ∀ q ∈ C.bounds, (q.1.eval (C.envAt k g st.data)).toNat < q.2)
    (hv : ∀ w ∈ W, ∀ i < 8, st.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (C.envAt k g st.data)) i))
    {rel : Option (BitVec 64 → Prop)} {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P g st.data) :
    At2 k (here c.m0 st.data) fsz (Quiet σ1 c.S (sentArgs c.a pv sp bytes) (here c.m0 st.data)) (Hp σ1 (here c.m0 st.data)) C P g st rel := by
  have H := hE.home
  have hB := h.enter hE hs hC
  have h0 := start_at (k := k) (P := fun _ _ ↦ True) hB.toBalanceEntry hS trivial
  have hr1 := H.rsp
  have hlow := fun {j} (hj : j < 31) ↦ hg j hj
  have hreg : C.regions g = c0.regions (startG (here c.m0 st.data)) := by
    unfold Cut.regions
    rw [hrs]
    refine List.map_congr_left fun p hp ↦ ?_
    have : p.1 < 31 := of_decide_eq_true (List.all_eq_true.mp (show rsF.all (fun p ↦ decide (p.1 < 31)) = true by decide +kernel) p hp)
    rw [hlow this]
  have hbase : ∀ r, (C.envAt k g st.data).base r = (c0.envAt k (startG (here c.m0 st.data)) (here c.m0 st.data)).base r := fun r ↦ by
    show ((C.regions g)[r]?.map (·.1)).getD 0 = ((c0.regions (startG (here c.m0 st.data)))[r]?.map (·.1)).getD 0
    rw [hreg]
  have hb0 : (C.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [hbase]; rfl
  have hlf : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz := H.sub hS
  have hfz : fsz = 2464 := rfl
  have hev : ∀ {j : Nat}, j < 31 → (Sym.var j).eval (C.envAt k g st.data) = startG (here c.m0 st.data) j := fun hj ↦ hlow hj
  -- A pushed register.
  have push : ∀ {o j : Nat} {r : Reg64} {a : BitVec 64}, (r, a) ∈ ProverAsm.Contract.Whir.pushed c.m0 → r.idx = j → a.toNat = (rspOf c.m0).toNat - fsz + o → o + 8 ≤ fsz → j < 18 → ∀ i < 8,
      st.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf ((Sym.var j).eval (C.envAt k g st.data)) i) := fun {o j r a} hm hj ha ho hj' i hi ↦ by
    subst hj
    rw [hev (by omega), startG_low hj', fixedG_reg]
    have hw := WordAt.get? (h.call.saved _ hm) hi
    rw [show a + BitVec.ofNat 64 i = rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (o + i) from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at hw
    exact hw.trans (congrArg some (toNat_word _ _))
  have hn : ∀ n ≤ 48, (rspOf c.m0 - BitVec.ofNat 64 n).toNat = (rspOf c.m0).toNat - n := fun n hn ↦ H.sub (by omega)
  refine ⟨hpc, ⟨fun r ↦ (hlow (by cases r <;> decide)).trans (h0.fixed.regs r), (hlow (by decide)).trans h0.fixed.ret, by rw [hlow (by decide)]; exact h0.fixed.base⟩, ?_,
    Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ by rw [hal] at hp; cases hp) (fun p hp ↦ by rw [hvr] at hp; cases hp) hbd, Kept.toRel (Kept.refl _), SameOutside.refl _ _,
    fun r b n hr _ i hi ↦ h0.outer r b n (by rw [← hreg]; exact hr) (by rw [show c0.born = [] from rfl]; exact List.not_mem_nil) i hi, fun r hr ↦ (by rw [hborn] at hr; cases hr), hP⟩
  · refine ProverAsm.Commit.X64.wfro_of (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · obtain ⟨r, hr⟩ := List.getElem?_of_mem (show x ∈ c0.regions (startG (here c.m0 st.data)) by rw [← hreg]; exact hx)
      exact h0.wf.noWrap r _ _ hr
    · obtain ⟨r, hr⟩ := List.getElem?_of_mem (show x ∈ c0.regions (startG (here c.m0 st.data)) by rw [← hreg]; exact hx)
      exact h0.wf.mapped r _ _ hr
    · show (C.regions g).Pairwise _
      rw [hreg, c0_regions]
      exact (start_facts hB.toBalanceEntry hS).2
  · exact hregs p hp
  · rw [hwords] at hw
    rcases List.mem_append.mp hw with hw | hw
    · unfold baseW at hw
      rcases List.mem_append.mp hw with hw | hw
      · -- the GOT slots and the stack arguments: the start's
        have hw0 : w ∈ c0.words := by
          rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)
          · exact List.mem_append_right _ hw
        have hk := h0.m.known w hw0 i hi
        have he : w.v.eval (C.envAt k g st.data) = w.v.eval (c0.envAt k (startG (here c.m0 st.data)) (here c.m0 st.data)) := by
          rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hw
            rfl
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
            have := List.mem_range.mp hj
            exact hev (by omega)
        show st.data.dmem.get? ((C.envAt k _ st.data).base w.r + _) = some (Sym.byteOf (w.v.eval (C.envAt k _ st.data)) i)
        rw [hbase, he]
        exact hk
      · show st.data.dmem.get? ((C.envAt k _ st.data).base w.r + _) = some (Sym.byteOf (w.v.eval (C.envAt k _ st.data)) i)
        simp only [pushW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> replace hi : i < 8 := hi <;> dsimp only <;> rw [hb0]
        · rw [hev (by decide), startG_low (by decide), show fixedG (here c.m0 st.data) fsz 16 = word st.data.dmem (rspOf c.m0) from rfl]
          have hm : Mapped st.data.dmem (rspOf c.m0) 8 := fun i hi ↦ h.call.stk_map H (H.stkR.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
          rw [← get?_of_word hm hi]
          exact congrArg _ (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega))
        · exact push (r := .rbp) (a := rspOf c.m0 - 8#64) (by simp [ProverAsm.Contract.Whir.pushed]) rfl (by rw [hn 8 (by omega)]; omega) (by omega) (by decide) i hi
        · exact push (r := .r15) (a := rspOf c.m0 - 16#64) (by simp [ProverAsm.Contract.Whir.pushed]) rfl (by rw [hn 16 (by omega)]; omega) (by omega) (by decide) i hi
        · exact push (r := .r14) (a := rspOf c.m0 - 24#64) (by simp [ProverAsm.Contract.Whir.pushed]) rfl (by rw [hn 24 (by omega)]; omega) (by omega) (by decide) i hi
        · exact push (r := .r13) (a := rspOf c.m0 - 32#64) (by simp [ProverAsm.Contract.Whir.pushed]) rfl (by rw [hn 32 (by omega)]; omega) (by omega) (by decide) i hi
        · exact push (r := .r12) (a := rspOf c.m0 - 40#64) (by simp [ProverAsm.Contract.Whir.pushed]) rfl (by rw [hn 40 (by omega)]; omega) (by omega) (by decide) i hi
        · exact push (r := .rbx) (a := rspOf c.m0 - 48#64) (by simp [ProverAsm.Contract.Whir.pushed]) rfl (by rw [hn 48 (by omega)]; omega) (by omega) (by decide) i hi
    · obtain ⟨hr, hn8⟩ := hW w hw
      rw [hn8] at hi
      show st.data.dmem.get? ((C.envAt k _ st.data).base w.r + _) = some (Sym.byteOf (w.v.eval (C.envAt k _ st.data)) i)
      rw [hr, hb0]
      exact hv w hw i hi
  · rw [hlab] at hp
    exact (hbase _).trans (h0.m.labels _ _ (by
      obtain ⟨l, r⟩ := p
      exact (show ∀ p ∈ labsF, c0.labels.lookup p.1 = some p.2 by decide +kernel) _ hp))

/-- **The state at a cut of the body is at the walks' cut `C`**, the ghosts read off the memory. Its regions are the start's and its words `baseW` and `W`; the runtime is counted as `σ1` (`Counts`). `hv`: the words of `W` that are no ghosts. -/
theorem Body.at2 (hE : AtEntry c) (h : Body c σ' lines own 0 st.data) (hs : Sent c pv sp bytes σ' st.data) {R : List (BitVec 64 × Nat)} {σ1 : RtState} (hC : Counts (psBlocks c pv) R own σ' σ1) (hS : fsz ≤ c.S) {C : Cut2} {W : List Write} (hW : framed W = true)
    (hpc : st.pc = Host.addrOf (k + C.i)) (hrs : C.rs = rsF) (hlab : C.labels = labsF) (hregs : C.regs = [(.rsp, .ptr 0 8)]) (hwords : C.words = baseW ++ W) (hborn : C.born = []) (hal : C.aliases = [])
    (hvr : C.vregs = []) (hbd : ∀ q ∈ C.bounds, (q.1.eval (C.envAt k (cutG W (here c.m0 st.data)) st.data)).toNat < q.2)
    (hv : ∀ w ∈ W, (∀ j, w.v ≠ .var j) → ∀ i < 8, st.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (C.envAt k (cutG W (here c.m0 st.data)) st.data)) i))
    {rel : Option (BitVec 64 → Prop)} {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (cutG W (here c.m0 st.data)) st.data) :
    At2 k (here c.m0 st.data) fsz (Quiet σ1 c.S (sentArgs c.a pv sp bytes) (here c.m0 st.data)) (Hp σ1 (here c.m0 st.data)) C P (cutG W (here c.m0 st.data)) st rel := by
  have H := hE.home
  have hr1 := H.rsp
  have hlf : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz := H.sub hS
  have hfz : fsz = 2464 := rfl
  have hf := fun w hw ↦ List.all_eq_true.mp hW w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  refine h.atCut hE hs hC hS (fun j hj ↦ cutG_low hW hj) (fun w hw ↦ (hf w hw).1.1) hpc hrs hlab (fun p hp ↦ ?_) hwords hborn hal hvr hbd (fun w hw i hi ↦ ?_) hP
  · rw [hregs, List.mem_singleton] at hp
    subst hp
    exact h.rsp_at hrs (cutG_base hW)
  · obtain ⟨⟨⟨hr, hn8⟩, ho⟩, hg⟩ := hf w hw
    by_cases hj : ∃ j, w.v = .var j
    · obtain ⟨j, hj⟩ := hj
      rw [hj] at hg ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
      have e : cutG W (here c.m0 st.data) j = word st.data.dmem (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 w.off) := by
        unfold cutG
        rw [hg.2]
        rfl
      show _ = some (Sym.byteOf (cutG W (here c.m0 st.data) j) i)
      have hm : Mapped st.data.dmem (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 w.off) 8 := fun i hi ↦ h.call.stk_map H (H.stkR.mpr (by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]; omega))
      rw [e, ← get?_of_word hm hi, BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact hv w hw (fun j he ↦ hj ⟨j, he⟩) i hi

/-- **The frame's bytes that two cuts of a re-entry have in shared words** are the same. -/
theorem frame_same {m1 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m1 fsz Out H A P g st rel) (hB : At2 k m1 fsz Out H B P' g' st' rel) (hrA : A.rs = rsF) (hrB : B.rs = rsF) (hg : ∀ j, XGhost j → g' j = g j) {L : List (Nat × Nat)}
    {W : List Write} (hc : frameChk L W = true) (hWA : ∀ w ∈ W, w ∈ A.words) (hWB : ∀ w ∈ W, w ∈ B.words) : FrSame m1 2456 (2456 + 8 + 64) L st.data.dmem st'.data.dmem := fun i hi hL ↦ by
  have hreg : B.regions g' = A.regions g := by
    unfold Cut.regions
    rw [hrA, hrB]
    refine List.map_congr_left fun p hp ↦ ?_
    have : p.1 < 31 := of_decide_eq_true (List.all_eq_true.mp (show rsF.all (fun p ↦ decide (p.1 < 31)) = true by decide +kernel) p hp)
    rw [hg _ ⟨by omega, by omega, by omega, by omega⟩]
  have hbase : ∀ r, (B.envAt k g' st'.data).base r = (A.envAt k g st.data).base r := fun r ↦ by
    show ((B.regions g')[r]?.map (·.1)).getD 0 = ((A.regions g)[r]?.map (·.1)).getD 0
    rw [hreg]
  have hb0 : (A.envAt k g st.data).base 0 = rspOf m1 - BitVec.ofNat 64 fsz := by
    show ((A.regions g)[0]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrA]
    show g 17 = _
    rw [← hA.fixed.base]
    bv_omega
  have hi' := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.or_eq_true] at hi'
  rcases hi' with h | h
  · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := hL r hr
    omega
  obtain ⟨w, hw, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hsh⟩, h1⟩, h2⟩ := h
  have e : slot m1 2456 i = (A.envAt k g st.data).base 0 + BitVec.ofNat 64 (w.off + (i + 8 - w.off)) := by
    rw [hb0, show w.off + (i + 8 - w.off) = 8 + i by omega, BitVec.ofNat_add, slot]
    show rspOf m1 - 2456#64 + _ = rspOf m1 - 2464#64 + (8#64 + _)
    generalize BitVec.ofNat 64 i = x
    bv_omega
  have hev : w.v.eval (B.envAt k g' st'.data) = w.v.eval (A.envAt k g st.data) := by
    cases hv : w.v with
    | lit _ => rfl
    | label _ => rfl
    | var j =>
      rw [hv] at hsh
      exact hg j (show j < 78 ∧ j ≠ 34 ∧ j ≠ 35 ∧ j ≠ 36 from of_decide_eq_true hsh)
    | ptr r o => exact congrArg (· + BitVec.ofInt 64 o) (hbase r)
    | _ =>
      rw [hv] at hsh
      exact absurd hsh Bool.false_ne_true
  have hkA := hA.m.known w (hWA w hw) (i + 8 - w.off) (by omega)
  have hkB := hB.m.known w (hWB w hw) (i + 8 - w.off) (by omega)
  rw [hr] at hkA hkB
  rw [hbase, hev] at hkB
  rw [e]
  exact hkB.trans hkA.symm

end

#guard_axioms Body.atCut
#guard_axioms Body.at2
#guard_axioms frame_same

end

end ProverAsm.Bus.X64.Balance.CutState
