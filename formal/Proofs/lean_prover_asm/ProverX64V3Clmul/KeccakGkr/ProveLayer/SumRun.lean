module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SumWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SumModel
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToProduct

/-!
# `prove_layer`: the workers' sums added up (x86-64)

`sums_total`: from `At741` to directive `883`: `tot` has the xor of all workers' sums, and the slots and their blocks are freed; or the `calloc` of `tot` was refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.FieldE (F192Unreduced)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Layer (emptyWord)
open ProverX64V3Clmul.KeccakGkr.Layer.Buckets
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The total's word `i` while the sums `v` are added to `u`, the words below `n` done. -/
def mixW (u v : ℕ → F192Unreduced) (n i : Nat) : Nat := if i < n then uW u i ^^^ uW v i else uW u i

/-- The blocks of the slots `w`, ..., `T - 1`, as the memory `d0` has them. -/
def restB (E : PartEnv) (M : PartModel) (T : Nat) (d0 : DataMem) (w : Nat) : List Region := (List.range' w (T - w)).flatMap fun i ↦ (partSlot E M).slots.H i d0

/-- The frame's words that the code after the sums reads. -/
def Wsm [Kraken.Labels] (c : LCall) (P : Nat) (rounds wt ob sb q : BitVec 64) : List (Nat × BitVec 64) :=
  [(208, BitVec.ofNat 64 c.X.T), (272, q), (5328, 24#64), (5336, ob), (5352, 24#64), (5360, sb), (2448, BitVec.ofNat 64 (c.tk P)), (2456, wt)] ++ (W1239 c P rounds 0).eraseIdx 3

/-- **In the loop over the slots**, at directive `i`: the slots before `w` are added up and freed, R14 is at slot `w'`. The memory `d0` is the loop's start's. -/
structure SumAt [Host] (k : Nat) (c : LCall) (P : Nat) (E : PartEnv) (M : PartModel) (rounds wt ob sb tot : BitVec 64) (lines : Nat → BitVec 64 × Nat) (d0 : DataMem) (V : ℕ → ℕ → F192Unreduced) (i w w' : Nat) (σ : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines ((tot, 73728) :: (restB E M c.X.T d0 w ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb))) c.sp c.pf c.h.proof σ i st
  kept : BlSame (restB E M c.X.T d0 w ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb)) d0 st.data.dmem
  words : FWs c st.data.dmem (Wsm c P rounds wt ob sb E.slots)
  r13 : reg st.data .r13 = E.slots + BitVec.ofNat 64 (128 * c.X.T)
  r14 : reg st.data .r14 = E.slots + BitVec.ofNat 64 (128 * w')
  r15 : reg st.data .r15 = tot
  total : Arr 8 st.data.dmem tot 9216 (uW (accF V w))

end

public section

/-- The code's number of sums. -/
theorem bz_eq (x : BitVec 64) : BinOp.apply .bzhi .W64 (BitVec.ofNat 64 1152921504606848511) (BinOp.apply .merge .W8 x (BitVec.ofNat 64 60)) = BitVec.ofNat 64 1535 := by
  have h : (low .W8 (x.replaceLow (low .W8 (BitVec.ofNat 64 60)))).toNat = 60 := congrArg BitVec.toNat (setWidth_replaceLow x 60#8)
  show ext .W64 (((low .W64 (BitVec.ofNat 64 1152921504606848511)).setWidth (low .W8 (x.replaceLow (low .W8 (BitVec.ofNat 64 60)))).toNat).setWidth _) = _
  rw [h]
  decide

section
variable [Host] {k S : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {tot sm : BitVec 64} {u v : ℕ → F192Unreduced}

omit [Host] in
theorem words_of [Kraken.Labels] {d : DataMem} {b : BitVec 64} {n : Nat} {f : Nat → Nat} (h : Arr 8 d b n f) (hf : ∀ i, f i < 2 ^ 64) {a : Nat} (ha : a + 24 ≤ n) {env : Env} {r g : Nat} (hr : env.base r = b + BitVec.ofNat 64 (8 * a))
    (hv : ∀ i < 24, env.vars (g + i) = BitVec.ofNat 64 (f (a + i))) :
    AllOf (fun w : Write ↦ WordAt d (env.base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval env).toNat) ((List.range 24).map fun i ↦ (⟨r, 8 * i, 8, .var (g + i)⟩ : Write)) :=
  NativeRustcX64.Sym.Cfg.allOf_of_forall fun w hw ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hi := List.mem_range.mp hi
    dsimp only
    rw [hr, ev_var, hv i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hf _), Prove.add_add_ofNat, show 8 * a + 8 * i = 8 * (a + i) by omega]
    exact h _ (by omega)

/-- **The sums of a slot are added in**, `24` words a turn. -/
theorem add_turns (hp : Placed Rows.layerCode k) (he : LEntry c) (Hs : LRun c lines bl sp' pf' pv σc s.data) (hbt : (tot, 73728) ∈ bl) (hbs : (sm, 73728) ∈ bl) (hne : ((tot, 73728) : Region) ≠ (sm, 73728))
    (hV : Arr 8 s.data.dmem sm 9216 (uW v)) (r15 : reg s.data .r15 = tot) (r12 : reg s.data .r12 = sm) (rdi : reg s.data .rdi = 73728#64) :
    ∀ m t, m + 1 + t = 384 → ∀ st, AtL k c lines bl sp' pf' pv σc 823 st → Ke c smR [(0, 16)] (fun _ ↦ False) (InRange tot 73728) σc σc s st → reg st.data .r8 = BitVec.ofNat 64 (192 * t) →
      Arr 8 st.data.dmem tot 9216 (mixW u v (24 * t)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl sp' pf' pv σc 845 st' ∧ Ke c smR [(0, 16)] (fun _ ↦ False) (InRange tot 73728) σc σc s st' ∧ Arr 8 st'.data.dmem tot 9216 (uW fun n ↦ (u n).xor (v n))) st := by
  intro m
  have hlt : ∀ n i, mixW u v n i < 2 ^ 64 := fun n i ↦ by
    unfold mixW
    split
    · exact Nat.xor_lt_two_pow (uW_lt _ _) (uW_lt _ _)
    · exact uW_lt _ _
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro t ht st H K r8 A
    have r15' := (K.regs .r15 (by simp [smR])).trans r15
    have r12' := (K.regs .r12 (by simp [smR])).trans r12
    have rdi' := (K.regs .rdi (by simp [smR])).trans rdi
    have V := K.arr he Hs hbs (Sub.refl _) (show 8 * 9216 ≤ 73728 by decide) hV fun q hq ↦ ⟨id, Hs.blk_off he hbt hbs hne hq⟩
    let vs : Nat → BitVec 64 := fun i ↦ if i < 24 then BitVec.ofNat 64 (mixW u v (24 * t) (24 * t + i)) else BitVec.ofNat 64 (uW v (24 * t + (i - 24)))
    have hs1 : Sub (tot, 73728) tot 73728 := Sub.refl _
    refine H.goW hp he [(tot + BitVec.ofNat 64 (8 * (24 * t)), 192), (sm + BitVec.ofNat 64 (8 * (24 * t)), 192)] vs oksmG ⟨rfl, rfl, trivial⟩ rfl ⟨hs1.reg he H.run hbt (by decide) (by omega), (Sub.refl _).reg he H.run hbs (by decide) (by omega), trivial⟩ ?_ trivial ?_
      ⟨?_, ?_, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩ ?_
    · rintro i j a b hi hj hij hr
      have hap := Sub.apart he H.run hbt hbs hne hs1 (Sub.refl _) (o := 8 * (24 * t)) (o' := 8 * (24 * t)) (m := 192) (m' := 192) (by decide) (by decide) (by omega) (by omega)
      match i, j, hi, hj with
      | 0, 0, _, _ => exact absurd rfl hij
      | 0, 1, hi, hj => cases hi; cases hj; exact hap
      | 1, _, _, _ => exact absurd (by simp) hr
      | 0, j + 2, _, hj => cases hj
      | i + 2, _, hi, _ => cases hi
    · refine allOf_app ?_ ?_
      · have := words_of (g := 0) (r := 1) A (hlt _) (a := 24 * t) (by omega) (env := VEnv st.data c.dc [(tot + BitVec.ofNat 64 (8 * (24 * t)), 192), (sm + BitVec.ofNat 64 (8 * (24 * t)), 192)] [2] vs) (by rfl) (fun i hi ↦ by
          show vs (0 + i) = _
          simp only [vs, Nat.zero_add, hi, ite_true])
        simpa only [Nat.zero_add] using this
      · exact words_of (g := 24) (r := 2) V (uW_lt _) (a := 24 * t) (by omega) (env := VEnv st.data c.dc [(tot + BitVec.ofNat 64 (8 * (24 * t)), 192), (sm + BitVec.ofNat 64 (8 * (24 * t)), 192)] [2] vs) (by rfl) (fun i hi ↦ by
          show vs (24 + i) = _
          simp only [vs, show ¬24 + i < 24 by omega, ite_false, Nat.add_sub_cancel_left])
    · show (Sym.bin _ _ _ _).eval _ = tot + BitVec.ofNat 64 (8 * (24 * t)) + BitVec.ofInt 64 0
      ev [r15', r8]
      rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_ofInt_zero]
      congr 2; omega
    · show (Sym.bin _ _ _ _).eval _ = sm + BitVec.ofNat 64 (8 * (24 * t)) + BitVec.ofInt 64 0
      ev [r12', r8]
      rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_ofInt_zero]
      congr 2; omega
    · exact fun q hq ↦ .inr ⟨_, hbt, inRange_sub (heap1 rfl rfl hq) (by show _ ≤ 73728; omega)⟩
    · exact fun q hq ↦ .inr ⟨_, hbt, inRange_sub (heap1 rfl rfl hq) (by show _ ≤ 73728; omega)⟩
    have key : ∀ j b st', Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [(tot + BitVec.ofNat 64 (8 * (24 * t)), 192), (sm + BitVec.ofNat 64 (8 * (24 * t)), 192)] [2] vs) (toSmG j b) st st' →
        Ke c smR [(0, 16)] (fun _ ↦ False) (InRange tot 73728) σc σc s st' ∧ reg st'.data .r8 = BitVec.ofNat 64 (192 * (t + 1)) ∧ Arr 8 st'.data.dmem tot 9216 (mixW u v (24 * (t + 1))) ∧ b = !decide (t + 1 = 384) := fun j b st' W ↦ by
      have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 192) (BitVec.ofNat 64 (192 * t)) = BitVec.ofNat 64 (192 * (t + 1)) := by
        rw [ProverX64V3Clmul.Trace.add_ofNat_apply]; congr 1; omega
      refine ⟨K.tt (W.kc rfl (by simp [toSmG, same, smR]) (by simp) (fun _ h ↦ absurd h List.not_mem_nil) fun q hq ↦ inRange_sub (heap1 rfl rfl hq) (by omega)), W.reg (v := .bin .add .W64 (.lit 192) (.reg .r8)) (by simp [toSmG]) (by rw [ev_bin, ev_lit, ev_reg, env_reg, r8, e1]),
        A.put (24 * t) 24 (fun i hi h1 h2 ↦ ?_) (fun i hi h ↦ ?_) (fun j hj h ↦ W.off he H.run hbt (Sub.refl _) rfl (r := 1) (o := 8 * (24 * t)) (m := 192) rfl (by show _ ≤ 73728; omega) (by show _ < 73728; omega) (by omega)), ?_⟩
      · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h1
        have hg : g < 24 := by omega
        have w := W.words (1, 8 * g, .bin .xor .W64 (.var g) (.var (24 + g))) (List.mem_map_of_mem (f := fun i ↦ ((1, 8 * i, .bin .xor .W64 (.var i) (.var (24 + i))) : Nat × Nat × Sym)) (List.mem_range.mpr hg))
        rw [show (Sym.bin .xor .W64 (.var g) (.var (24 + g))).eval (VEnv st.data c.dc [(tot + BitVec.ofNat 64 (8 * (24 * t)), 192), (sm + BitVec.ofNat 64 (8 * (24 * t)), 192)] [2] vs) = BitVec.ofNat 64 (mixW u v (24 * (t + 1)) (24 * t + g)) by
          rw [ev_bin, ev_var, ev_var, xor_ap]
          show vs g ^^^ vs (24 + g) = _
          simp only [vs, hg, show ¬24 + g < 24 by omega, ite_true, ite_false, Nat.add_sub_cancel_left, mixW, show ¬24 * t + g < 24 * t by omega, show 24 * t + g < 24 * (t + 1) by omega]
          rw [BitVec.ofNat_xor], BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt _ _)] at w
        have w : WordAt st'.data.dmem (tot + BitVec.ofNat 64 (8 * (24 * t)) + BitVec.ofNat 64 (8 * g)) 8 _ := w
        rwa [Prove.add_add_ofNat, show 8 * (24 * t) + 8 * g = 8 * (24 * t + g) by omega] at w
      · unfold mixW
        rcases h with h | h
        · rw [ite_eq_left (by omega), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · have := W.conds _ (List.mem_singleton_self _)
        dsimp only at this
        rw [← this, ev_not, ev_cmp, ev_bin, ev_lit, ev_reg, env_reg, ev_reg, env_reg, r8, e1, rdi', show (73728#64 : BitVec 64) = BitVec.ofNat 64 73728 from rfl, ProverX64V3Clmul.Trace.eq_apply (by decide) (by omega)]
        congr 1
        exact decide_eq_decide.mpr (by omega)
  · refine ⟨fun st' _ W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · have := (key _ _ _ W).2.2.2
      simp at this; omega
    · obtain ⟨k1, -, k3, -⟩ := key _ _ _ W
      refine .done _ ⟨H', k1, k3.congr fun i hi ↦ ?_⟩
      rw [uW_xor]
      exact ite_eq_left (by omega)
  · refine ⟨fun st' H' W ↦ ?_, fun st' _ W ↦ ?_, trivial⟩
    · obtain ⟨k1, k2, k3, -⟩ := key _ _ _ W
      exact ih (t + 1) (by omega) st' H' k1 k2 k3
    · have := (key _ _ _ W).2.2.2
      simp at this; omega

/-! ## The blocks -/

omit [Host] in
theorem Arr.same {w n m : Nat} {d d' : DataMem} {p : BitVec 64} {f : Nat → Nat} (h : Arr w d p n f) (hs : BlSame bl d d') (hb : (p, m) ∈ bl) (hm : w * n ≤ m) : Arr w d' p n f :=
  h.agree fun j hj ↦ hs _ hb _ (inRange_of_lt _ (by show j < m; omega))

/-- **A call of `free`** on a block in the middle. -/
theorem AtCall.freeMid {R : MachineState → Prop} (L : Lib c S) (he : LEntry c) {j : Nat} {l1 l2 : List Region} {b : Region} (h0 : Reaches s st) (H : AtCall k c lines (l1 ++ b :: l2) sp' pf' pv σc "free" j st) (hdi : reg st.data .rdi = b.1)
    (cont : ∀ st' σ', AtL k c lines (l1 ++ l2) sp' pf' pv σ' j st' → Kp c σc [(0, 16)] (InRange b.1 b.2) (fun _ ↦ False) σ' st st' → BlSame (l1 ++ l2) st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hb : b ∈ l1 ++ b :: l2 := List.mem_append_right _ (List.mem_cons_self ..)
  have h0b := (H.run.blocks b hb).2.1
  have hp := List.pairwise_append.mp H.run.blApart
  refine H.free L he h0 hdi hb (bl' := l1 ++ l2) ((List.sublist_cons_self ..).append_left _) (fun h ↦ ?_) fun st' σ' h1 h2 h3 _ ↦ cont st' σ' h1 h2 h3
  rcases List.mem_append.mp h with h | h
  · exact apart_ne (b := b) (b' := b) (hp.2.2 b h b (List.mem_cons_self ..)) h0b rfl
  · exact apart_ne (b := b) (b' := b) ((List.pairwise_cons.mp hp.2.1).1 b h) h0b rfl

variable {P : Nat} {E : PartEnv} {M : PartModel} {rounds wt ob sb : BitVec 64} {d0 : DataMem} {V : ℕ → ℕ → F192Unreduced} {σ : RtState}

omit [Host] in
theorem restB_step {T w : Nat} (hw : w < T) : restB E M T d0 w = (partSlot E M).slots.H w d0 ++ restB E M T d0 (w + 1) := by
  unfold restB
  rw [show T - w = (T - (w + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

omit [Host] in
theorem restB_end {T : Nat} : restB E M T d0 T = [] := by unfold restB; rw [Nat.sub_self]; rfl

/-- **To the next slot**, or the end. -/
theorem SumAt.next (hT : 128 * c.X.T < 2 ^ 64) {i w : Nat} (hw : w < c.X.T) (he : LEntry c) (Q : SumAt k c P E M rounds wt ob sb tot lines d0 V i (w + 1) w σ st) {env : Env} (e : ∀ r, env.regs r = NativeRustcX64.reg st.data r)
    {j : Nat} {b : Bool} {st' : MachineState} (H' : AtL k c lines ((tot, 73728) :: (restB E M c.X.T d0 (w + 1) ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb))) c.sp c.pf c.h.proof σ j st')
    (W : Went k c lines ((tot, 73728) :: (restB E M c.X.T d0 (w + 1) ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb))) c.sp c.pf c.h.proof σ env (toSmI j b) st st') :
    SumAt k c P E M rounds wt ob sb tot lines d0 V j (w + 1) (w + 1) σ st' ∧ b = decide (w + 1 = c.X.T) := by
  have hB := W.blocks he Q.at_.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have e1 : smNx.eval env = E.slots + BitVec.ofNat 64 (128 * (w + 1)) := by
    unfold smNx
    rw [ev_bin, ev_reg, e, Q.r14, ev_lit]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.sub_eq_add_neg, show -BitVec.ofNat 64 18446744073709551488 = BitVec.ofNat 64 128 by decide, Prove.add_add_ofNat, show 128 * w + 128 = 128 * (w + 1) by omega]
  refine ⟨⟨H', Q.kept.trans (hB.sub fun _ h ↦ List.mem_cons_of_mem _ h), W.fwKeep Q.words, W.sam Q.r13 (by simp [toSmI, same]) (e _), W.reg (v := smNx) (by simp [toSmI]) e1, W.sam Q.r15 (by simp [toSmI, same]) (e _), Q.total.same hB (List.mem_cons_self ..) (by decide)⟩, ?_⟩
  have := W.conds _ (List.mem_singleton_self _)
  dsimp only at this
  rw [← this, ev_cmp, e1, ev_reg, e, Q.r13]
  simp only [CmpOp.apply, low_W64]
  refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h := congrArg BitVec.toNat (add_left_cancel h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT, Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- A word of a slot. -/
theorem SumAt.slot {i w w' : Nat} (hw : w' < c.X.T) (Q : SumAt k c P E M rounds wt ob sb tot lines d0 V i w w' σ st) {o v : Nat} (ho : o + 8 ≤ 128) (h : WordAt d0 (slotAddr E w' + BitVec.ofNat 64 o) 8 v) :
    WordAt st.data.dmem (slotAddr E w' + BitVec.ofNat 64 o) 8 v := by
  unfold slotAddr at h ⊢
  rw [Prove.add_add_ofNat] at h ⊢
  exact Q.kept.word (m := 128 * c.X.T) (List.mem_append_right _ (List.mem_cons_self ..)) (by omega) h

/-- **Within a full slot**, its payloads and rows freed: at directive `i`, since the state `s`; `sm` has its sums, `R` are the blocks after them. -/
structure SlotMid [Host] (k : Nat) (c : LCall) (P : Nat) (E : PartEnv) (rounds wt ob sb tot sm : BitVec 64) (w : Nat) (R : List Region) (lines : Nat → BitVec 64 × Nat) (i : Nat) (σ : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines ((tot, 73728) :: (sm, 73728) :: R) c.sp c.pf c.h.proof σ i st
  words : FWs c st.data.dmem ((48, 1536#64) :: Wsm c P rounds wt ob sb E.slots)
  r12 : reg st.data .r12 = sm
  r13 : reg st.data .r13 = E.slots + BitVec.ofNat 64 (128 * c.X.T)
  r14 : reg st.data .r14 = E.slots + BitVec.ofNat 64 (128 * w)
  r15 : reg st.data .r15 = tot

omit [Host] in
/-- The blocks at a full slot. -/
theorem restB_full {w : Nat} (hw : w < c.X.T) (hne : wordOf d0 (slotAddr E w) 8 ≠ emptyWord) {p : Place} (hp0 : slotPlace d0 E w = p) {R : List Region} (hR : restB E M c.X.T d0 (w + 1) ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb) = R) :
    restB E M c.X.T d0 w ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb) = (p.pl, 307200) :: (p.rows, 36864) :: (p.sums, 73728) :: R := by
  rw [restB_step hw, List.append_assoc, hR]
  show (if _ then _ else _) ++ R = _
  rw [ite_eq_right (show ¬wordOf d0 ((partSlot E M).at_ w) 8 = emptyWord from hne)]
  show (slotPlace d0 E w).blocks ++ R = _
  rw [hp0]
  rfl

/-- From `766` to `791`: the payloads and the rows are freed. -/
theorem slot_frees (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) {w : Nat} (hw : w < c.X.T) (hH : SlotHolds E w (V w) d0) (Q : SumAt k c P E M rounds wt ob sb tot lines d0 V 766 w w σ st) {p : Place} (hp0 : slotPlace d0 E w = p) {R : List Region}
    (hbl : restB E M c.X.T d0 w ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb) = (p.pl, 307200) :: (p.rows, 36864) :: (p.sums, 73728) :: R) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', SlotMid k c P E rounds wt ob sb tot p.sums w R lines 791 σ' st' ∧ reg st'.data .rbx = 1536#64 ∧ BlSame ((tot, 73728) :: (p.sums, 73728) :: R) st.data.dmem st'.data.dmem) st := by
  obtain ⟨H, B, f, r13, r14, r15, A⟩ := id Q
  have hqb : (E.slots, 128 * c.X.T) ∈ (tot, 73728) :: (restB E M c.X.T d0 w ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb)) := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))
  have hqb0 : (E.slots, 128 * c.X.T) ∈ restB E M c.X.T d0 w ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb) := List.mem_append_right _ (List.mem_cons_self ..)
  have R1 : Reg1 c.dc st.data (slotAddr E w, 128) := (H.run.block_reg he hqb).sub (by decide) (by show _ ≤ 128 * c.X.T; omega)
  -- the slot's words
  have cap := fun (j : Nat) h1 h2 ↦ Q.slot hw (o := 8 * j) (by omega) (hH.1 j h1 h2)
  have ptr : ∀ o, o + 8 ≤ 128 → WordAt st.data.dmem (slotAddr E w + BitVec.ofNat 64 o) 8 (ProverX64V3Clmul.KeccakGkr.Skip.wordAt d0 (slotAddr E w + BitVec.ofNat 64 o)).toNat := fun o ho ↦ by
    have e : wordOf st.data.dmem (slotAddr E w + BitVec.ofNat 64 o) 8 = wordOf d0 (slotAddr E w + BitVec.ofNat 64 o) 8 := wordOf_congr fun i hi ↦ by
      unfold slotAddr
      rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
      exact B _ hqb0 _ (inRange_of_lt _ (by show _ < 128 * c.X.T; omega))
    refine ⟨fun i hi ↦ by rw [Prove.add_add_ofNat]; exact R1.2.1 _ (by omega), ?_⟩
    rw [e]
    unfold ProverX64V3Clmul.KeccakGkr.Skip.wordAt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide))]
  have pp : p = ⟨ProverX64V3Clmul.KeccakGkr.Skip.wordAt d0 (slotAddr E w + 8#64), ProverX64V3Clmul.KeccakGkr.Skip.wordAt d0 (slotAddr E w + 32#64), ProverX64V3Clmul.KeccakGkr.Skip.wordAt d0 (slotAddr E w + 56#64)⟩ := hp0.symm
  rw [hbl] at H B
  have g := H.got he (f := "free") (by decide)
  refine H.go hp he [(slotAddr E w, 128), (gotAddr "free", 8)] [1, 2] (vals [0, p.pl, p.rows, p.sums]) (Host.addrOf (k + 783)).toBitVec (known := []) oksmC ⟨rfl, rfl, trivial⟩ ⟨R1, g.1, trivial⟩ (ap_ro (by simp; omega)) trivial
    ⟨g.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ trivial ⟨?_, got_al "free" (r := 2) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · exact cap 0 (by decide) (by decide)
  · rw [pp]; exact ptr 8 (by decide)
  · exact cap 3 (by decide) (by decide)
  · rw [pp]; exact ptr 32 (by decide)
  · exact cap 6 (by decide) (by decide)
  · rw [pp]; exact ptr 56 (by decide)
  · exact cap 8 (by decide) (by decide)
  · show reg st.data .r14 = slotAddr E w + BitVec.ofInt 64 0
    rw [r14, ProverX64V3Clmul.Trace.add_ofInt_zero]; rfl
  have H1 := W1.call he H (ours0 rfl) (l := "free") (j := 783) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have f1 := (W1.fws [(48, .lit 1536, 1536#64), (176, .var 2, p.rows), (80, .lit 1536, 1536#64)] (by simp [toSmC]) ⟨rfl, rfl, rfl, trivial⟩).append (W1.fwKeep f)
  -- the payloads
  refine H1.freeMid (l1 := [(tot, 73728)]) (b := (p.pl, 307200)) L he W1.reach (W1.reg (v := .var 1) (by simp [toSmC]) rfl) fun st2 σ2 H2 K2 B2 ↦ ?_
  have f2 := K2.fw f1
  have g := H2.got he (f := "free") (by decide)
  refine H2.go hp he [(gotAddr "free", 8)] [1] (vals [p.rows]) (Host.addrOf (k + 791)).toBitVec (known := [(.rbx, .lit 1)]) oksmD ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) ⟨(K2.regs .rbx rfl).trans (W1.reg (v := .lit 1) (by simp [toSmC]) rfl), trivial⟩
    ⟨g.2, f2.get 1 rfl, f2.get 2 rfl, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  have H3 := W3.call he H2 (ours0 rfl) (l := "free") (j := 791) rfl rfl
  have B3 := W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  -- the rows
  refine H3.freeMid (l1 := [(tot, 73728)]) (b := (p.rows, 36864)) L he W3.reach (W3.reg (v := .var 0) (by simp [toSmD]) rfl) fun st4 σ4 H4 K4 B4 ↦ ?_
  have f4 := K4.fw (W3.fwKeep f2)
  have r3 : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg st4.data r = reg st1.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl
    exact (K4.regs r hc).trans ((W3.regs (r, .reg r) (by simp [toSmD, same] at hr ⊢; tauto)).trans (K2.regs r hc))
  refine .done _ ⟨σ4, ⟨H4, f4.sub fun p h ↦ ?_, (r3 .r12 (by simp)).trans (W1.reg (v := .var 3) (by simp [toSmC]) rfl), (r3 .r13 (by simp)).trans (W1.sam r13 (by simp [toSmC, same])), (r3 .r14 (by simp)).trans (W1.sam r14 (by simp [toSmC, same])),
    (r3 .r15 (by simp)).trans (W1.sam r15 (by simp [toSmC, same]))⟩, (K4.regs .rbx rfl).trans (W3.reg (v := .lit 1536) (by simp [toSmD]) rfl), (((B1.sub fun _ h ↦ ?_).trans (B2.sub fun _ h ↦ ?_)).trans (B3.sub fun _ h ↦ ?_)).trans B4⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ (List.mem_cons_self ..)
    · exact List.mem_append_right _ h
  all_goals simp only [List.mem_cons, List.cons_append, List.nil_append] at h ⊢; tauto

/-- From `791` to `845`: the sums are added in. -/
theorem slot_adds (hp : Placed Rows.layerCode k) (he : LEntry c) {w : Nat} {R : List Region} (Q : SlotMid k c P E rounds wt ob sb tot sm w R lines 791 σ st) (rbx : reg st.data .rbx = 1536#64) (A : Arr 8 st.data.dmem tot 9216 (uW u))
    (V0 : Arr 8 st.data.dmem sm 9216 (uW v)) :
    Eventually (step1 Host.exe) (fun st' ↦ SlotMid k c P E rounds wt ob sb tot sm w R lines 845 σ st' ∧ reg st'.data .rdx = 1536#64 ∧ reg st'.data .rsi = 1536#64 ∧ Arr 8 st'.data.dmem tot 9216 (uW fun n ↦ (u n).xor (v n)) ∧ BlSame R st.data.dmem st'.data.dmem) st := by
  have H4 := Q.at_
  refine H4.goW hp he [] (fun _ ↦ 0) oksmF trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) ⟨rbx, trivial⟩ trivial trivial trivial trivial ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st5 H5 W5 ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_not, ev_cmp, ev_bin, ev_bin, ev_lit, ev_lit, ev_reg, bz_eq, ev_lit]
    decide
  have B5 := W5.blocks he H4.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have hct : ctS.eval (VEnv st.data c.dc [] [] (fun _ ↦ 0)) = BitVec.ofNat 64 1536 := by
    unfold ctS
    rw [ev_ite, ev_cmp]
    simp only [ev_bin, ev_lit, ev_reg, bz_eq]
    decide
  have r12₅ := W5.sam Q.r12 (by simp [toSmF, same])
  have r15₅ := W5.sam Q.r15 (by simp [toSmF, same])
  have hbt : (tot, 73728) ∈ (tot, 73728) :: (sm, 73728) :: R := List.mem_cons_self ..
  have hbs : (sm, 73728) ∈ (tot, 73728) :: (sm, 73728) :: R := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hts : ((tot, 73728) : Region) ≠ (sm, 73728) := apart_ne ((List.pairwise_cons.mp H5.run.blApart).1 _ (List.mem_cons_self ..)) (show 0 < 73728 by decide)
  have V5 := V0.same B5 hbs (by decide)
  have A5 := A.same B5 hbt (by decide)
  refine (add_turns hp he H5.run hbt hbs hts V5 r15₅ r12₅ (W5.reg (v := .bin .add .W64 smEnd (.bin .mul .W64 smEnd (.lit 2))) (by simp [toSmF]) (by simp only [smEnd, ev_bin, ev_lit, hct]; decide)) 383 0 rfl st5 H5 (Ke.start he H5 _ (by simp))
    (W5.reg (v := .lit 0) (by simp [toSmF]) rfl) (A5.congr fun i _ ↦ (ite_eq_right (Nat.not_lt_zero i)).symm)).bind fun st6 ⟨H6, K6, A6⟩ ↦ .done _ ?_
  have f6 := K6.fw (W5.fwKeep Q.words)
  have B6 : BlSame R st5.data.dmem st6.data.dmem := K6.blk he H5.run (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) fun b hb x hx ↦ ⟨id, H5.run.head_off he (List.mem_cons_of_mem _ hb) hx⟩
  exact ⟨⟨H6, f6, (K6.regs .r12 (by simp [smR])).trans r12₅, (K6.regs .r13 (by simp [smR])).trans (W5.sam Q.r13 (by simp [toSmF, same])), (K6.regs .r14 (by simp [smR])).trans (W5.sam Q.r14 (by simp [toSmF, same])), (K6.regs .r15 (by simp [smR])).trans r15₅⟩,
    (K6.regs .rdx (by simp [smR])).trans (W5.reg (v := ctS) (by simp [toSmF]) hct), (K6.regs .rsi (by simp [smR])).trans (W5.reg (v := .bin .and .W32 (.un .trunc .W32 ctS) (.lit 4092)) (by simp [toSmF]) (by simp only [ev_bin, ev_un, ev_lit, hct]; decide)), A6,
    (B5.sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)).trans B6⟩

/-- From `845` to `876`: the sums are freed. -/
theorem slot_last (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) {w : Nat} {R : List Region} (Q : SlotMid k c P E rounds wt ob sb tot sm w R lines 845 σ st) (rdx : reg st.data .rdx = 1536#64) (rsi : reg st.data .rsi = 1536#64) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', AtL k c lines ((tot, 73728) :: R) c.sp c.pf c.h.proof σ' 876 st' ∧ FWs c st'.data.dmem (Wsm c P rounds wt ob sb E.slots) ∧ reg st'.data .r13 = reg st.data .r13 ∧ reg st'.data .r14 = reg st.data .r14 ∧
      reg st'.data .r15 = reg st.data .r15 ∧ BlSame ((tot, 73728) :: R) st.data.dmem st'.data.dmem) st := by
  have H6 := Q.at_
  have g := H6.got he (f := "free") (by decide)
  refine H6.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 876)).toBitVec (known := [(.rdx, .lit 1536), (.rsi, .lit 1536)]) oksmH ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) ⟨rdx, rsi, trivial⟩
    ⟨g.2, Q.words.get 0 rfl, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st7 W7 _ ↦ ?_, trivial⟩
  have H7 := W7.call he H6 (ours0 rfl) (l := "free") (j := 876) rfl rfl
  have B7 := W7.blocks he H6.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  refine H7.freeMid (l1 := [(tot, 73728)]) (b := (sm, 73728)) L he W7.reach ((W7.reg (v := .reg .r12) (by simp [toSmH]) rfl).trans Q.r12) fun st8 σ8 H8 K8 B8 ↦ .done _ ⟨σ8, H8, (K8.fw (W7.fwKeep Q.words)).sub fun _ h ↦ List.mem_cons_of_mem _ h,
    (K8.regs .r13 rfl).trans (W7.sam rfl (by simp [toSmH, same])), (K8.regs .r14 rfl).trans (W7.sam rfl (by simp [toSmH, same])), (K8.regs .r15 rfl).trans (W7.sam rfl (by simp [toSmH, same])), (B7.sub fun _ h ↦ ?_).trans B8⟩
  simp only [List.mem_cons] at h ⊢; tauto

/-- **A full slot**: its payloads and rows are freed, its sums added in and freed. -/
theorem slot_full (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) {w : Nat} (hw : w < c.X.T) (hne : wordOf d0 (slotAddr E w) 8 ≠ emptyWord) (hH : SlotHolds E w (V w) d0) (Q : SumAt k c P E M rounds wt ob sb tot lines d0 V 766 w w σ st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', SumAt k c P E M rounds wt ob sb tot lines d0 V 876 (w + 1) w σ' st') st := by
  obtain ⟨p, hp0⟩ : ∃ p, slotPlace d0 E w = p := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, restB E M c.X.T d0 (w + 1) ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb) = R := ⟨_, rfl⟩
  have hbl := restB_full hw hne hp0 hR
  have B := Q.kept
  rw [hbl] at B
  have V0 : Arr 8 d0 p.sums 9216 (uW (V w)) := hp0 ▸ hH.arr
  refine (slot_frees hp L he hw hH Q hp0 hbl).bind fun s1 ⟨σ1, Q1, rbx, B1⟩ ↦ (slot_adds hp he Q1 rbx (Q.total.same B1 (List.mem_cons_self ..) (by decide)) ((V0.same B (m := 73728) (by simp) (by decide)).same B1 (m := 73728) (by simp) (by decide))).bind
    fun s2 ⟨Q2, rdx, rsi, A2, B2⟩ ↦ (slot_last hp L he Q2 rdx rsi).mono fun s3 ⟨σ3, H3, f3, a13, a14, a15, B3⟩ ↦ ⟨σ3, hR ▸ H3, ?_, f3, a13.trans Q2.r13, a14.trans Q2.r14, a15.trans Q2.r15, A2.same B3 (List.mem_cons_self ..) (by decide)⟩
  rw [hR]
  exact (((B.sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))).trans (B1.sub fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))).trans B2).trans (B3.sub fun _ h ↦ List.mem_cons_of_mem _ h)

/-- The next place of the loop. -/
abbrev nxI (T w : Nat) : Nat := if w + 1 = T then 877 else 766

theorem SumAt.hop (hT : 128 * c.X.T < 2 ^ 64) {i w : Nat} (hw : w < c.X.T) (he : LEntry c) (Q : SumAt k c P E M rounds wt ob sb tot lines d0 V i (w + 1) w σ st) {env : Env} (e : ∀ r, env.regs r = NativeRustcX64.reg st.data r)
    {j : Nat} {b : Bool} {st' : MachineState} (H' : AtL k c lines ((tot, 73728) :: (restB E M c.X.T d0 (w + 1) ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb))) c.sp c.pf c.h.proof σ j st')
    (W : Went k c lines ((tot, 73728) :: (restB E M c.X.T d0 (w + 1) ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb))) c.sp c.pf c.h.proof σ env (toSmI j b) st st') (hj : j = if b then 877 else 766) :
    ∃ σ', SumAt k c P E M rounds wt ob sb tot lines d0 V (nxI c.X.T w) (w + 1) (w + 1) σ' st' := by
  obtain ⟨Q2, hb⟩ := Q.next hT hw he e H' W
  have e : nxI c.X.T w = j := by rw [hj, hb]; by_cases h : w + 1 = c.X.T <;> simp [nxI, h]
  exact ⟨σ, e ▸ Q2⟩

/-- From `876`. -/
theorem slot_hop (hp : Placed Rows.layerCode k) (he : LEntry c) (hT : 128 * c.X.T < 2 ^ 64) {w : Nat} (hw : w < c.X.T) (Q : SumAt k c P E M rounds wt ob sb tot lines d0 V 876 (w + 1) w σ st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', SumAt k c P E M rounds wt ob sb tot lines d0 V (nxI c.X.T w) (w + 1) (w + 1) σ' st') st :=
  Q.at_.goW hp he [] (fun _ ↦ 0) oksmI trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun _ H' W ↦ .done _ (Q.hop hT hw he (fun _ ↦ rfl) H' W rfl), fun _ H' W ↦ .done _ (Q.hop hT hw he (fun _ ↦ rfl) H' W rfl), trivial⟩

/-- An empty slot is skipped. -/
theorem slot_empty (hp : Placed Rows.layerCode k) (he : LEntry c) (hT : 128 * c.X.T < 2 ^ 64) {w : Nat} (hw : w < c.X.T) (hA : wordOf d0 (slotAddr E w) 8 = emptyWord) (hV : V w = zeroSums) (Q : SumAt k c P E M rounds wt ob sb tot lines d0 V 766 w w σ st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', SumAt k c P E M rounds wt ob sb tot lines d0 V (nxI c.X.T w) (w + 1) (w + 1) σ' st') st := by
  have hb : restB E M c.X.T d0 w = restB E M c.X.T d0 (w + 1) := by
    rw [restB_step hw, show (partSlot E M).slots.H w d0 = [] from ite_eq_left hA]
    rfl
  have hqb : ∀ w, (E.slots, 128 * c.X.T) ∈ restB E M c.X.T d0 w ++ ((E.slots, 128 * c.X.T) :: blG c P rounds wt ob sb) := fun _ ↦ List.mem_append_right _ (List.mem_cons_self ..)
  have R1 : Reg1 c.dc st.data (slotAddr E w, 128) := (Q.at_.run.block_reg he (List.mem_cons_of_mem _ (hqb w))).sub (by decide) (by show _ ≤ 128 * c.X.T; omega)
  have W0 : WordAt st.data.dmem (slotAddr E w + BitVec.ofNat 64 0) 8 18446744073709551615 := by
    rw [BitVec.add_zero]
    refine ⟨fun i hi ↦ R1.2.1 i (by show i < 128; omega), (wordOf_congr fun i hi ↦ ?_).trans hA⟩
    unfold slotAddr
    rw [Prove.add_add_ofNat]
    exact Q.kept _ (hqb w) _ (inRange_of_lt _ (by show _ < 128 * c.X.T; omega))
  have r14 : reg st.data .r14 = slotAddr E w + BitVec.ofInt 64 0 := by rw [Q.r14, ProverX64V3Clmul.Trace.add_ofInt_zero]; rfl
  have Q1 : SumAt k c P E M rounds wt ob sb tot lines d0 V 766 (w + 1) w σ st := by
    obtain ⟨H, B, f, r13, r14, r15, A⟩ := Q
    rw [hb] at H B
    refine ⟨H, B, f, r13, r14, r15, A.congr fun i _ ↦ ?_⟩
    show _ = uW (fun n ↦ (accF V w n).xor (V w n)) i
    rw [uW_xor, hV, uW_zero, Nat.xor_zero]
  exact Q1.at_.goW hp he [(slotAddr E w, 128)] (fun _ ↦ 0) oksmE ⟨rfl, trivial⟩ rfl ⟨R1, trivial⟩ (ap_ro (by simp)) trivial ⟨W0, trivial⟩ ⟨r14, trivial⟩ trivial trivial trivial ⟨ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun _ H' W ↦ .done _ (Q1.hop hT hw he (fun _ ↦ rfl) H' W rfl), fun _ H' W ↦ .done _ (Q1.hop hT hw he (fun _ ↦ rfl) H' W rfl), trivial⟩

/-- **One slot**, from `766`. -/
theorem slot_step (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (hT : 128 * c.X.T < 2 ^ 64) {ks : Nat → List Claim} {w : Nat} (hw : w < c.X.T) (hA : (partSlot E M).After w (ks w) d0) (hV : V w = (partSlot E M).val (ks w))
    (Q : SumAt k c P E M rounds wt ob sb tot lines d0 V 766 w w σ st) : Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', SumAt k c P E M rounds wt ob sb tot lines d0 V (nxI c.X.T w) (w + 1) (w + 1) σ' st') st := by
  unfold Layer.WSlot.After at hA
  split at hA
  · next hk => exact slot_empty hp he hT hw hA (by rw [hV, hk]; rfl) Q
  · exact (slot_full hp L he hw hA.1 (by rw [hV]; exact hA.2) Q).bind fun _ ⟨_, Q1⟩ ↦ slot_hop hp he hT hw Q1

/-- **All slots.** -/
theorem slot_loop (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) (hT : 128 * c.X.T < 2 ^ 64) {ks : Nat → List Claim} (hV : ∀ w < c.X.T, V w = (partSlot E M).val (ks w)) (hA : ∀ w < c.X.T, (partSlot E M).After w (ks w) d0) : ∀ m w, m + 1 + w = c.X.T → ∀ σ st,
    SumAt k c P E M rounds wt ob sb tot lines d0 V 766 w w σ st →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', SumAt k c P E M rounds wt ob sb tot lines d0 V 877 c.X.T c.X.T σ' st') st
  | 0, w, hw, σ, st, Q => (slot_step hp L he hT (by omega) (hA w (by omega)) (hV w (by omega)) Q).mono fun st' ⟨σ', h⟩ ↦ ⟨σ', by
      have e : w + 1 = c.X.T := by omega
      rw [show nxI c.X.T w = 877 from ite_eq_left e, e] at h
      exact h⟩
  | m + 1, w, hw, σ, st, Q => (slot_step hp L he hT (by omega) (hA w (by omega)) (hV w (by omega)) Q).bind fun st' ⟨σ', h⟩ ↦ by
      rw [show nxI c.X.T w = 766 from ite_eq_right (by omega)] at h
      exact slot_loop hp L he hT hV hA m (w + 1) (by omega) σ' st' h

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
