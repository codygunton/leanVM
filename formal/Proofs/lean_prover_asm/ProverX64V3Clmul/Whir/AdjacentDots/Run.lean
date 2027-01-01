module

public import ProverX64V3Clmul.Whir.AdjacentDots.State
import all ProverX64V3Clmul.Whir.AdjacentDots.State
import all ProverX64V3Clmul.Whir.AdjacentDots.Edges
import all ProverX64V3Clmul.Whir.AdjacentDots.Walks

/-!
# `whir::adjacent_dots` meets its contract (x86-64)

`sE` the entry; `s39`, `names67`, `stage`, `s628` a block: its elements' place, their names, its code and the next block; `s664`, `names688`, `s688` the pairs past
the blocks; `s757` the return. `dotsRun`: **`DotsRun`**.
-/

namespace ProverX64V3Clmul.Whir.AdjacentDots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr (StepSums.word_bytes)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums
  (Sums F192sAt accW limb limbN inG Tab in_of noH Term den num_eq nv_lit nv_add nv_mul nv_shl nv_shr nv_ite nv_lt nv_eq nv_not pv_add pv_add' pv_zero pv_neg alias_eq edgeC mkσG
    sumsByte sumsByte_eq den_addT)
open ProverX64V3Clmul.Whir.Slots (Cx Good Regs Keep lookN lookN_named tabOf tabN tabOf_sound tabsC_end limC leafX edgeX edgeC_low atCut)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)

set_option Elab.async false

section
variable [Kraken.Labels]

/-- The entry's ghosts. -/
def gE0 (m : MachineData) (j : Nat) : BitVec 64 := if j = 18 then addrOf dotsOne else fixedG m 920 j

theorem gE0_fixed (m : MachineData) : Fixed m 920 (gE0 m) := by
  have e : ∀ j < 18, gE0 m j = fixedG m 920 j := fun j hj ↦ ite_eq_right (by omega)
  refine ⟨fun r ↦ (e r.idx (by cases r <;> decide)).trans (fixedG_reg _ _ r), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

end

variable [Host] {A : DotsAt} {F G : ℕ → F192} {m : MachineData} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **An edge**: a leaf of the walk from `A'` is at `B`. -/
theorem next (h : DotsPre A F G m) {A' B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 920 (cx A m).Out noH A' P g st) (hR : Regs (cx A m) A' g) {S : SState} (hm : Match (A'.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {new : List (Sym × Nat × Int)} (hok : edgeC σ A' B p S dirtyF dirtyF new = true)
    (hl : limC 920 A' dirtyF dirtyF = true) (hK : Keep (cx A m) st.data) (hR' : Fixed m 920 (gOf σ (A'.envAt k g st.data)) → Regs (cx A m) B (gOf σ (A'.envAt k g st.data)))
    (hal : ∀ q ∈ new, q.1.eval (B.envAt k (gOf σ (A'.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σ (A'.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : Keep (cx A m) st1.data → P' (gOf σ (A'.envAt k g st.data)) st1.data) : Eventually tr (AtD k (cx A m) B P') st1 :=
  .done _ ⟨_, edgeX (good h) hA hR hm hpc hok hl (hR' (hA.fixed.of_low fun j hj ↦ by simp only [gOf, fixed_sv (by simpa using (edgeC_low hok).2) hj]; rfl)) hal
    (hP ((leafX (good h) hA hR hm (edgeC_low hok).1 hl).1 hK))⟩

/-! ## The entry -/

theorem atEntry (h : DotsPre A F G m) : At2 k m 920 (cx A m).Out noH entry (fun _ _ ↦ True) (gE0 m) ⟨m, Host.addrOf k⟩ := by
  have hf := gE0_fixed m
  have hg := good h
  refine atCut (x := cx A m) hg hf (regs1 h hf rfl (by decide +kernel)) rfl rfl (Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)) trivial
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    have hr := (hf.regs r).symm
    cases r
    case rsp =>
      show rspOf m = gE0 m 17 + BitVec.ofInt 64 ((920 : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact hf.base.symm
    case rdi => exact hr.trans (BitVec.add_zero _).symm
    all_goals exact hr
  · have hw' : w ∈ [(⟨0, 920, 8, .var 16⟩ : Write), ⟨2, 0, 8, .lit 1⟩] := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · show m.dmem.get? (gE0 m 17 + BitVec.ofNat 64 (920 + i)) = some (Sym.byteOf (gE0 m 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := h.stack.2.2 (dotsStack + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · show m.dmem.get? (addrOf dotsOne + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf 1#64 i)
      rw [Nat.zero_add, h.one.1.byte hi]
      unfold Sym.byteOf
      rw [Nat.pow_mul]
      rfl
  · have hp' : p ∈ [(oneL, 2)] := hp
    rw [List.mem_singleton.mp hp']
    rfl
  · have hp' : p ∈ [alignFactAt 0 112 16] := hp
    rw [List.mem_singleton.mp hp']
    show (BinOp.apply .and .W64 (gE0 m 17 + BitVec.ofInt 64 (112 : Int)) (BitVec.ofNat 64 15)).toNat < 1
    simp only [BinOp.apply, low_W64, ext_W64]
    have h1 := hg.fb hf
    have h2 : (rspOf m).toNat % 16 = 8 := hg.al
    have h1 : (gE0 m 17).toNat + 920 = (rspOf m).toNat := h1
    have h3 := (hg.frameB hf (i := 112) (by show 112 < 920 + 8; decide)).2
    rw [show BitVec.ofInt 64 (112 : Int) = BitVec.ofNat 64 112 from rfl, BitVec.toNat_and, h3, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- The blocks' number. -/
theorem blocks (h : DotsPre A F G m) {env : Env} {j : Nat} (hj : env.vars j = BitVec.ofNat 64 A.n) : (shr4 j).eval env = BitVec.ofNat 64 (A.n / 16) :=
  nv_shr (a := .var j) hj (by have := h.lt; omega) (n := 4) (by decide)

/-- **From the entry** to the first block, or past the blocks. -/
theorem sE (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) :
    Eventually tr (fun st ↦ (A.n / 16 = 0 ∧ AtD k (cx A m) c664 (P664 A F G m) st) ∨ AtD k (cx A m) c39 (P39 A F G m 0) st) ⟨m, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) h
  have hf := hA.fixed
  have hn := h.lt
  have hR := regs1 h hf (B := entry) rfl (by decide +kernel)
  have hK : Keep (cx A m) m := ⟨h.rule.df, .refl _ _⟩
  have b8 := blocks h (env := entry.envAt k (gE0 m) m) (j := 8) ((hf.regs .r8).trans h.r8)
  have b3 := blocks h (env := entry.envAt k (gE0 m) m) (j := 3) ((hf.regs .rdx).trans h.rdx)
  have bm := mns_ev b8 b3 (by omega)
  have bz := isZero_ev bm (by omega)
  refine At2.walkR hl hp hA (hR.cutIn (good h) hf) wE ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : A.n / 16 = 0 := of_decide_eq_true (bz.symm.trans hc.1)
    have hv := vE_664
    simp only [Bool.and_eq_true] at hv
    have h18 : gOf gE_664 (entry.envAt k (gE0 m) m) 18 = addrOf dotsOne := (valsC_same hv.1 (by simp)).trans rfl
    refine (next (B := c664) (P' := P664 A F G m) h hA hR hm hpc kE_664 (by decide +kernel) hK (fun hf' ↦ regs1 h hf' h18 (by decide +kernel)) (fun q hq ↦ by cases hq)
      fun hK' ↦ ⟨⟨⟨hK', h18⟩, (valsC_get hv.1 (by simp)).trans b8, (valsC_get hv.1 (by simp)).trans b3⟩, fun i hi ↦ ?_⟩).monoR fun _ h ↦ .inl ⟨hz, h⟩
    rw [accC_get hv.2 hi, hz]
    exact (accW_zero hi).symm
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : ¬ A.n / 16 = 0 := of_decide_eq_false (bz.symm.trans hc.1)
    have hv := vE_39
    simp only [Bool.and_eq_true] at hv
    have h18 : gOf gE_39 (entry.envAt k (gE0 m) m) 18 = addrOf dotsOne := (valsC_same hv.1 (by simp)).trans rfl
    refine (next (B := c39) (P' := P39 A F G m 0) h hA hR hm hpc kE_39 (by decide +kernel) hK (fun hf' ↦ regs1 h hf' h18 (by decide +kernel)) (fun q hq ↦ by cases hq)
      fun hK' ↦ ⟨⟨⟨hK', h18⟩, (valsC_get hv.1 (by simp)).trans b8, (valsC_get hv.1 (by simp)).trans b3⟩, by omega,
        (valsC_get hv.1 (by simp)).trans bm, valsC_get (s := .lit 0) hv.1 (by simp), fun i hi ↦ ?_⟩).monoR fun _ h ↦ .inr h
    rw [accC_get hv.2 hi]
    exact (accW_zero hi).symm

/-! ## A block -/

/-- **A block's elements' place.** -/
theorem s39 (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {j : Nat} {st : MachineState}
    (hA : AtD k (cx A m) c39 (P39 A F G m j) st) : Eventually tr (AtD k (cx A m) b67' (P67 A F G m j)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hn := h.lt
  have hj := hP.hj
  have hR := regs1 h hA.fixed (B := c39) hP.g18 (by decide +kernel)
  have v208 : (Sym.var 208).eval (c39.envAt k g st.data) = BitVec.ofNat 64 j := hP.g208
  have v4 : (Sym.var 4).eval (c39.envAt k g st.data) = A.fp := (hA.fixed.regs .rsi).trans h.rsi
  have v2 : (Sym.var 2).eval (c39.envAt k g st.data) = A.bp := (hA.fixed.regs .rcx).trans h.rcx
  have o : off39.eval (c39.envAt k g st.data) = BitVec.ofNat 64 (384 * j) :=
    (nv_add (nv_shl v208 (by decide)) (nv_mul (nv_shl v208 (by decide)) 2)).trans (num_eq (by omega))
  have hv := v39
  simp only [Bool.and_eq_true] at hv
  have g2 : gOf g39 (c39.envAt k g st.data) 210 = A.fp + BitVec.ofNat 64 (384 * j) :=
    (valsC_get hv.1 (by simp [ad])).trans ((pv_add (pv_zero v4) o).trans (by rw [Nat.zero_add]))
  have g3 : gOf g39 (c39.envAt k g st.data) 211 = A.bp + BitVec.ofNat 64 (384 * j) :=
    (valsC_get hv.1 (by simp [ad])).trans ((pv_add (pv_zero v2) o).trans (by rw [Nat.zero_add]))
  have g1 : gOf g39 (c39.envAt k g st.data) 209 = BitVec.ofNat 64 (384 * j) := (valsC_get hv.1 (by simp)).trans o
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) w39 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have lo : ∀ i < 18, gOf g39 (c39.envAt k g st.data) i = g i := fun i hi ↦ by
    simp only [gOf, fixed_sv (by simpa using (edgeC_low k39).2) hi]; rfl
  have a : ∀ {j' : Nat} {B : BitVec 64}, j' < 18 → g j' = B → (ad (.var j') (.var 209)).eval (b67'.envAt k (gOf g39 (c39.envAt k g st.data)) st1.data) = B + BitVec.ofNat 64 (384 * j) := fun hj' hb ↦
    (pv_add (pv_zero ((lo _ hj').trans hb)) g1).trans (by rw [Nat.zero_add])
  refine next h hA hR hm hpc k39 (by decide +kernel) hP.keep (fun hf' ↦ regs2 h hf' ((valsC_same hv.1 (by simp [same])).trans hP.g18) (o := 384 * j) (sz := 384) (by omega) (by decide) g2 g3
    (by decide +kernel)) (fun q hq ↦ ?_) fun hK' ↦
    { keep := hK', hj := hj, g209 := g1, g210 := g2, g211 := g3,
      g18 := (valsC_same hv.1 (by simp [same])).trans hP.g18, g44 := (valsC_same hv.1 (by simp [same])).trans hP.g44, g45 := (valsC_same hv.1 (by simp [same])).trans hP.g45,
      g46 := (valsC_same hv.1 (by simp [same])).trans hP.g46, g208 := (valsC_same hv.1 (by simp [same])).trans hP.g208, acc := fun i hi ↦ (accC_get hv.2 hi).trans (hP.acc i hi) }
  have hq' : q ∈ [(ad (.var 4) (.var 209), 3, (0 : Int)), (ad (.var 2) (.var 209), 4, 0)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl
  · exact alias_eq (a (by decide) v4) g2 (by show ((384 * j : Nat) : Int) + 0 = _; omega)
  · exact alias_eq (a (by decide) v2) g3 (by show ((384 * j : Nat) : Int) + 0 = _; omega)

/-- **Its elements named**: `f`'s from `0`, `b`'s from `16`. -/
theorem names67 (h : DotsPre A F G m) {j : Nat} {st : MachineState} (hA : AtD k (cx A m) b67' (P67 A F G m j) st) :
    ∃ g, At2 k m 920 (cx A m).Out noH b67 (P67 A F G m j) g st ∧ (∀ q < 16, inG g q = F (16 * j + q)) ∧ ∀ q < 16, inG g (16 + q) = G (16 * j + q) := by
  obtain ⟨g, hA⟩ := hA
  have hj := hA.p.hj
  obtain ⟨g', hA2, -⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) blockW hA learn67 fun g' hg' ↦ by
    have e : ∀ j, ¬ (100 ≤ j ∧ j < 196) → g' j = g j := fun j hj ↦ hg' j fun w hw e ↦ hj (by
      have hb : ∀ w ∈ blockW, 100 ≤ w.2.2 ∧ w.2.2 < 196 := by decide +kernel
      rw [e]; exact hb w hw)
    have hP := hA.p
    exact { keep := hP.keep, hj := hP.hj, g18 := (e _ (by decide)).trans hP.g18, g44 := (e _ (by decide)).trans hP.g44, g45 := (e _ (by decide)).trans hP.g45,
            g46 := (e _ (by decide)).trans hP.g46, g208 := (e _ (by decide)).trans hP.g208, g209 := (e _ (by decide)).trans hP.g209,
            g210 := (e _ (by decide)).trans hP.g210, g211 := (e _ (by decide)).trans hP.g211, acc := fun i hi ↦ (e _ (by omega)).trans (hP.acc i hi) }
  have hA2 : At2 k m 920 (cx A m).Out noH b67 (P67 A F G m j) g' st := hA2
  have hK := hA2.p.keep
  have hw : (List.range 48).all (fun j ↦ decide ((⟨3, 8 * j, 8, .var (100 + (3 * 0 + j))⟩ : Write) ∈ b67.words) && decide ((⟨4, 8 * j, 8, .var (100 + (3 * 16 + j))⟩ : Write) ∈ b67.words)) = true := by
    decide +kernel
  refine ⟨g', hA2, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have := elts h.f (keepF h hK) (g := g') (s := 16 * j) (c := 16) (v := 0) (hA2.p.g210.trans (by rw [← Nat.mul_assoc])) (by omega) (fun i hi o ho ↦
      hA2.m.known _ (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi))).1) o ho) q hq
    rwa [Nat.zero_add] at this
  · exact elts h.b (keepG h hK) (g := g') (s := 16 * j) (c := 16) (v := 16) (hA2.p.g211.trans (by rw [← Nat.mul_assoc])) (by omega) (fun i hi o ho ↦
      hA2.m.known _ (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi))).2) o ho) q hq

/-- **From one cut of a block's code to the next.** -/
theorem stage (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {j : Nat} {g0 : Nat → BitVec 64} {d0 : MachineData}
    (h0 : P67 A F G m j g0 d0) {A' B : Cut2} {S : SState} {σ : List (Nat × Sym)} {e : Tab} (gs : List Nat)
    (hw : run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts A'.i A'.S = some [⟨[], S, .at B.i⟩]) (hok : edgeC σ A' B 5 S dirtyF dirtyF [] = true)
    (hσ : σ.all (fun p ↦ decide (220 ≤ p.1)) = true) (hli : limC 920 A' dirtyF dirtyF = true)
    (hRA : Slots.regsC 920 A' [(18, 8), (210, 384), (211, 384)] [(5, 96)] = true) (hRB : Slots.regsC 920 B [(18, 8), (210, 384), (211, 384)] [(5, 96)] = true)
    {st : MachineState} (hA : AtD k (cx A m) A' (PB A m g0 e) st) : Eventually tr (AtD k (cx A m) B (PB A m g0 (tabOf 108 σ gs e))) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hj := h0.hj
  have rg : ∀ {g : Nat → BitVec 64} {C : Cut2}, (∀ i < 220, g i = g0 i) → Slots.regsC 920 C [(18, 8), (210, 384), (211, 384)] [(5, 96)] = true → Fixed m 920 g → Regs (cx A m) C g :=
    fun e hC hf ↦ regs2 h hf ((e _ (by decide)).trans h0.g18) (o := 384 * j) (sz := 384) (by omega) (by decide) ((e _ (by decide)).trans h0.g210) ((e _ (by decide)).trans h0.g211) hC
  have hR := rg hP.low hRA hA.fixed
  have hlow : ∀ i < 220, gOf σ (A'.envAt k g st.data) i = g i := fun i hi ↦ by
    have : sv σ i = .var i := by
      unfold sv
      rw [List.lookup_eq_none_iff.mpr fun p hp ↦ by
        have := of_decide_eq_true (List.all_eq_true.mp hσ p hp)
        have hne : i ≠ p.1 := by omega
        simpa using hne]
      rfl
    unfold gOf
    rw [this]; rfl
  have hlow' : ∀ i < 220, gOf σ (A'.envAt k g st.data) i = g0 i := fun i hi ↦ (hlow i hi).trans (hP.low i hi)
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) hw ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  refine next h hA hR hm hpc hok hli hP.keep (rg hlow' hRB) (fun q hq ↦ by cases hq) fun hK ↦ ⟨hK, hlow', fun i l hi ↦ ?_⟩
  by_cases hc : 100 ≤ i ∧ i < 100 + 108
  · refine (hlow i (by omega)).trans (hP.tab i l ?_)
    rw [lookN_named hc] at hi ⊢
    exact hi
  · unfold lookN at hi
    rw [ite_eq_right hc] at hi
    exact tabOf_sound (env := A'.envAt k g st.data) hP.tab hi

/-- **A block's code.** -/
theorem block (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m 920 (cx A m).Out noH b67 (P67 A F G m j) g st) : Eventually tr (AtD k (cx A m) b628 (PB A m g (tabN 108 blockSteps [] 9))) st := by
  have h0 := hA.p
  have hA0 : AtD k (cx A m) b67 (PB A m g []) st := ⟨g, hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h0.keep, fun _ _ ↦ rfl, look_nil⟩
  refine Eventually.bindR (stage hp h hl h0 (List.range' 220 25) w67 k106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA0) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 220 37) w106 k145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 220 49) w145 k184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 220 65) w184 k223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 220 77) w223 k285 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 220 89) w285 k346 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 220 105) w346 k409 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 220 121) w409 k472 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  exact stage hp h hl h0 (List.range' 220 12) w472 k628 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

/-- **The sums with a block's pairs.** -/
theorem block_acc {j : Nat} {g0 g : Nat → BitVec 64} {d d0 : MachineData} (h0 : P67 A F G m j g0 d0) (hF : ∀ q < 16, inG g0 q = F (16 * j + q))
    (hG : ∀ q < 16, inG g0 (16 + q) = G (16 * j + q)) (hB : PB A m g0 (tabN 108 blockSteps [] 9) g d) {i : Nat} (hi : i < 12) :
    g (gaEnd i) = accW (dots F G (8 * (j + 1))) i := by
  obtain ⟨l, hl, he⟩ := endC_sound (tabsC_end blockTabs 9 rfl) hi
  have hn : ¬ (100 ≤ gaEnd i ∧ gaEnd i < 100 + 108) := by
    have : ∀ i < 12, ¬ (100 ≤ gaEnd i ∧ gaEnd i < 100 + 108) := by decide
    exact this i hi
  rw [hB.tab (gaEnd i) l (by unfold lookN; rw [ite_eq_right hn]; exact hl), he,
    den_pairsT (s := dots F G (8 * j)) ((limbN_g g0 _).trans ((congrArg g0 (by omega)).trans (h0.acc i hi))) hi 8]
  rw [dots_congr (F' := fun i ↦ F (2 * (8 * j) + i)) (G' := fun i ↦ G (2 * (8 * j) + i)) (fun q hq ↦ (hF q hq).trans (by rw [← Nat.mul_assoc]))
    (fun q hq ↦ (hG q hq).trans (by rw [← Nat.mul_assoc])), dots_add]
  rfl

/-- **After a block**: the next one, or past the blocks. -/
theorem s628 (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {j : Nat} {g0 : Nat → BitVec 64} {d0 : MachineData}
    (h0 : P67 A F G m j g0 d0) (hF : ∀ q < 16, inG g0 q = F (16 * j + q)) (hG : ∀ q < 16, inG g0 (16 + q) = G (16 * j + q)) {st : MachineState}
    (hA : AtD k (cx A m) b628 (PB A m g0 (tabN 108 blockSteps [] 9)) st) :
    Eventually tr (fun st ↦ (j + 1 = A.n / 16 ∧ AtD k (cx A m) c664 (P664 A F G m) st) ∨ AtD k (cx A m) c39 (P39 A F G m (j + 1)) st) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hj := h0.hj
  have hn := h.lt
  have lo := hP.low
  have hR := regs2 h hA.fixed (B := b628) ((lo _ (by decide)).trans h0.g18) (o := 384 * j) (sz := 384) (by omega) (by decide) ((lo _ (by decide)).trans h0.g210) ((lo _ (by decide)).trans h0.g211)
    (by decide +kernel)
  have v208 : (Sym.var 208).eval (b628.envAt k g st.data) = BitVec.ofNat 64 j := (lo _ (by decide)).trans h0.g208
  have v46 : (Sym.var 46).eval (b628.envAt k g st.data) = BitVec.ofNat 64 (A.n / 16) := (lo _ (by decide)).trans h0.g46
  have vz := nv_not (nv_eq (nv_add v208 (nv_lit 1)) v46 (by omega) (by omega))
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) w628 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : ¬ j + 1 = A.n / 16 := of_decide_eq_true (vz.symm.trans hc.1)
    have hv := v628_39
    simp only [Bool.and_eq_true] at hv
    refine (next (B := c39) (P' := P39 A F G m (j + 1)) h hA hR hm hpc k628_39 (by decide +kernel) hP.keep (fun hf' ↦ regs1 h hf' ((valsC_same hv.1 (by simp [same])).trans ((lo _ (by decide)).trans h0.g18)) (by decide +kernel))
      (fun q hq ↦ by cases hq) fun hK' ↦ ?_).monoR fun _ h ↦ .inr h
    exact { keep := hK', hj := by omega, g208 := (valsC_get hv.1 (by simp [ad])).trans (nv_add v208 (nv_lit 1)),
            g18 := (valsC_same hv.1 (by simp [same])).trans ((lo _ (by decide)).trans h0.g18), g44 := (valsC_same hv.1 (by simp [same])).trans ((lo _ (by decide)).trans h0.g44),
            g45 := (valsC_same hv.1 (by simp [same])).trans ((lo _ (by decide)).trans h0.g45), g46 := (valsC_same hv.1 (by simp [same])).trans ((lo _ (by decide)).trans h0.g46),
            acc := fun i hi ↦ (accC_get hv.2 hi).trans (block_acc h0 hF hG hP hi) }
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : j + 1 = A.n / 16 := Decidable.not_not.mp (of_decide_eq_false (vz.symm.trans hc.1))
    have hv := v628_664
    simp only [Bool.and_eq_true] at hv
    refine (next (B := c664) (P' := P664 A F G m) h hA hR hm hpc k628_664 (by decide +kernel) hP.keep (fun hf' ↦ regs1 h hf' ((valsC_same hv.1 (by simp [same])).trans ((lo _ (by decide)).trans h0.g18)) (by decide +kernel))
      (fun q hq ↦ by cases hq) fun hK' ↦ ?_).monoR fun _ h ↦ .inl ⟨hz, h⟩
    exact { keep := hK',
            g18 := (valsC_same hv.1 (by simp [same])).trans ((lo _ (by decide)).trans h0.g18), g44 := (valsC_same hv.1 (by simp [same])).trans ((lo _ (by decide)).trans h0.g44),
            g45 := (valsC_same hv.1 (by simp [same])).trans ((lo _ (by decide)).trans h0.g45),
            acc := fun i hi ↦ (accC_get hv.2 hi).trans ((block_acc h0 hF hG hP hi).trans (by rw [hz])) }

/-- **The blocks from block `j` on.** -/
theorem allBlocks (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) : ∀ (r j : Nat), j + r = A.n / 16 → ∀ {st : MachineState},
    AtD k (cx A m) c39 (P39 A F G m j) st → Eventually tr (AtD k (cx A m) c664 (P664 A F G m)) st
  | 0, j, hr, st, ⟨g, hA⟩ => by have := hA.p.hj; omega
  | r + 1, j, hr, st, hA => by
    refine Eventually.bindR (s39 hp h hl hA) fun st1 hA ↦ ?_
    obtain ⟨g, hA, hF, hG⟩ := names67 h hA
    have h0 := hA.p
    exact Eventually.bindR (block hp h hl hA) fun st2 hA ↦ Eventually.bindR (s628 hp h hl h0 hF hG hA) fun st3 hA ↦ hA.elim (fun hA ↦ .done _ hA.2) fun hA ↦
      allBlocks hp h hl r (j + 1) (by omega) hA

/-! ## The pairs past the blocks -/

/-- The first pair's address past the blocks. -/
theorem past_ev {env : Env} {j M : Nat} (h : env.vars j = BitVec.ofNat 64 M) : (past j).eval env = BitVec.ofNat 64 (384 * M) :=
  (nv_shl (nv_add (a := .var j) h (nv_mul (a := .var j) h 2)) (by decide)).trans (num_eq (by omega))

/-- **Past the blocks**: done, or to the first pair. -/
theorem s664 (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState}
    (hA : AtD k (cx A m) c664 (P664 A F G m) st) :
    Eventually tr (fun st ↦ AtD k (cx A m) c757 (P757 A F G m) st ∨ AtD k (cx A m) c688' (P688 A F G m 0) st) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hn := h.lt
  have hR := regs1 h hA.fixed (B := c664) hP.g18 (by decide +kernel)
  have v4 : (Sym.var 4).eval (c664.envAt k g st.data) = A.fp := (hA.fixed.regs .rsi).trans h.rsi
  have v2 : (Sym.var 2).eval (c664.envAt k g st.data) = A.bp := (hA.fixed.regs .rcx).trans h.rcx
  have b8 := tail_count (env := c664.envAt k g st.data) (j := 8) ((hA.fixed.regs .r8).trans h.r8) (by omega)
  have b3 := tail_count (env := c664.envAt k g st.data) (j := 3) ((hA.fixed.regs .rdx).trans h.rdx) (by omega)
  have bm := mns_ev b8 b3 (by omega)
  have bz := isZero_ev bm (by omega)
  have p5 := past_ev (env := c664.envAt k g st.data) (j := 45) hP.g45
  have p4 := past_ev (env := c664.envAt k g st.data) (j := 44) hP.g44
  have f7 : fst47.eval (c664.envAt k g st.data) = A.fp + BitVec.ofNat 64 (384 * (A.n / 16) + 40) :=
    (pv_add' (nv_lit 40) (pv_add (pv_zero v4) p5)).trans (by rw [Nat.zero_add, Nat.add_comm])
  have f8 : fst48.eval (c664.envAt k g st.data) = A.bp + BitVec.ofNat 64 (384 * (A.n / 16) + 40) :=
    (pv_add' (nv_lit 40) (pv_add' p4 (pv_zero v2))).trans (by rw [Nat.add_zero, Nat.add_comm])
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) w664 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : A.n / 2 % 8 = 0 := of_decide_eq_true (bz.symm.trans hc.1)
    have hv := v664_757
    simp only [Bool.and_eq_true] at hv
    exact (next (B := c757) (P' := P757 A F G m) h hA hR hm hpc k664_757 (by decide +kernel) hP.keep (fun hf' ↦ regs1 h hf' ((valsC_same hv.1 (by simp [same])).trans hP.g18) (by decide +kernel))
      (fun q hq ↦ by cases hq) fun hK' ↦ ⟨⟨hK', (valsC_same hv.1 (by simp [same])).trans hP.g18⟩, fun i hi ↦ (accC_get hv.2 hi).trans ((hP.acc i hi).trans (by
        rw [show 8 * (A.n / 16) = A.n / 2 by omega]))⟩).monoR fun _ h ↦ .inl h
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : ¬ A.n / 2 % 8 = 0 := of_decide_eq_false (bz.symm.trans hc.1)
    have hv := v664_688
    simp only [Bool.and_eq_true] at hv
    obtain ⟨⟨hv, ha1⟩, ha2⟩ := hv
    have g2 : gOf g664_688 (c664.envAt k g st.data) 210 = A.fp + BitVec.ofNat 64 (384 * (A.n / 16) + 48 * 0) :=
      (valsC_get hv (by simp [ad])).trans ((pv_neg f7 (c := 40) (by omega) (by decide)).trans (by rw [Nat.add_sub_cancel, Nat.mul_zero, Nat.add_zero]))
    have g3 : gOf g664_688 (c664.envAt k g st.data) 211 = A.bp + BitVec.ofNat 64 (384 * (A.n / 16) + 48 * 0) :=
      (valsC_get hv (by simp [ad])).trans ((pv_neg f8 (c := 40) (by omega) (by decide)).trans (by rw [Nat.add_sub_cancel, Nat.mul_zero, Nat.add_zero]))
    have g7 := (valsC_get (env := c664.envAt k g st.data) hv (j := 47) (by simp)).trans f7
    have g8 := (valsC_get (env := c664.envAt k g st.data) hv (j := 48) (by simp)).trans f8
    have g9 := (valsC_get (env := c664.envAt k g st.data) hv (j := 209) (by simp)).trans (nv_lit 0)
    have h18 := (valsC_same (env := c664.envAt k g st.data) hv (j := 18) (by simp)).trans hP.g18
    have cn := nv_shl32 bm (Nat.mod_lt _ (by decide))
    refine (next (B := c688') (P' := P688 A F G m 0) h hA hR hm hpc k664_688 (by decide +kernel) hP.keep (fun hf' ↦ regs2 h hf' h18 (sz := 48) (by omega) (by decide) g2 g3 (by decide +kernel)) (fun q hq ↦ ?_) fun hK' ↦
      { keep := hK', g18 := h18, hp := by omega, g47 := g7, g48 := g8, g210 := g2, g211 := g3, g209 := g9,
        g49 := (valsC_get hv (by simp [cnt16])).trans ((nv_add cn (nv_mul cn 2)).trans (num_eq (by omega))),
        acc := fun i hi ↦ (accC_get ha1 hi).trans (hP.acc i hi), tail := fun i hi ↦ (accC_get ha2 hi).trans (accW_zero hi).symm }).monoR fun _ h ↦ .inr h
    have hq' : q ∈ [(ad (.var 47) (.var 209), 3, (40 : Int)), (ad (.var 48) (.var 209), 4, 40)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact alias_eq (pv_add g7 g9) g2 (by push_cast; omega)
    · exact alias_eq (pv_add g8 g9) g3 (by push_cast; omega)

/-- **A pair's elements named**: `f`'s from `0`, `b`'s from `2`. -/
theorem names688 (h : DotsPre A F G m) {p : Nat} {st : MachineState} (hA : AtD k (cx A m) c688' (P688 A F G m p) st) :
    ∃ g, At2 k m 920 (cx A m).Out noH c688 (P688 A F G m p) g st ∧ (∀ q < 2, inG g q = F (16 * (A.n / 16) + 2 * p + q)) ∧
      ∀ q < 2, inG g (2 + q) = G (16 * (A.n / 16) + 2 * p + q) := by
  obtain ⟨g, hA⟩ := hA
  have hpp := hA.p.hp
  obtain ⟨g', hA2, -⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) pairW hA learn688 fun g' hg' ↦ by
    have e : ∀ j, ¬ (100 ≤ j ∧ j < 112) → g' j = g j := fun j hj ↦ hg' j fun w hw e ↦ hj (by
      have hb : ∀ w ∈ pairW, 100 ≤ w.2.2 ∧ w.2.2 < 112 := by decide +kernel
      rw [e]; exact hb w hw)
    have hP := hA.p
    exact { keep := hP.keep, hp := hP.hp, g18 := (e _ (by decide)).trans hP.g18, g47 := (e _ (by decide)).trans hP.g47, g48 := (e _ (by decide)).trans hP.g48,
            g49 := (e _ (by decide)).trans hP.g49, g209 := (e _ (by decide)).trans hP.g209, g210 := (e _ (by decide)).trans hP.g210, g211 := (e _ (by decide)).trans hP.g211,
            acc := fun i hi ↦ (e _ (by omega)).trans (hP.acc i hi), tail := fun i hi ↦ (e _ (by omega)).trans (hP.tail i hi) }
  have hA2 : At2 k m 920 (cx A m).Out noH c688 (P688 A F G m p) g' st := hA2
  have hK := hA2.p.keep
  have hw : (List.range 6).all (fun j ↦ decide ((⟨3, 8 * j, 8, .var (100 + (3 * 0 + j))⟩ : Write) ∈ c688.words) && decide ((⟨4, 8 * j, 8, .var (100 + (3 * 2 + j))⟩ : Write) ∈ c688.words)) = true := by
    decide +kernel
  have hs : 24 * (16 * (A.n / 16) + 2 * p) = 384 * (A.n / 16) + 48 * p := by omega
  refine ⟨g', hA2, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have := elts h.f (keepF h hK) (g := g') (s := 16 * (A.n / 16) + 2 * p) (c := 2) (v := 0) (hA2.p.g210.trans (by rw [hs])) (by omega) (fun i hi o ho ↦
      hA2.m.known _ (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi))).1) o ho) q hq
    rwa [Nat.zero_add] at this
  · exact elts h.b (keepG h hK) (g := g') (s := 16 * (A.n / 16) + 2 * p) (c := 2) (v := 2) (hA2.p.g211.trans (by rw [hs])) (by omega) (fun i hi o ho ↦
      hA2.m.known _ (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi))).2) o ho) q hq

/-- The pairs' sums with one pair more. -/
theorem pair_acc {p : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : P688 A F G m p g d) (hF : ∀ q < 2, inG g q = F (16 * (A.n / 16) + 2 * p + q))
    (hG : ∀ q < 2, inG g (2 + q) = G (16 * (A.n / 16) + 2 * p + q)) {i : Nat} (hi : i < 12) : den (limbN (inG g)) (pairsT 2 84 i 1) =
      accW (dots (fun i ↦ F (2 * (8 * (A.n / 16)) + i)) (fun i ↦ G (2 * (8 * (A.n / 16)) + i)) (p + 1)) i := by
  rw [den_pairsT (s := dots (fun i ↦ F (2 * (8 * (A.n / 16)) + i)) (fun i ↦ G (2 * (8 * (A.n / 16)) + i)) p) ((limbN_g g _).trans ((congrArg g (by omega)).trans (hP.tail i hi))) hi 1,
    dots_congr (F' := fun i ↦ F (2 * (8 * (A.n / 16)) + (2 * p + i))) (G' := fun i ↦ G (2 * (8 * (A.n / 16)) + (2 * p + i)))
      (fun q hq ↦ (hF q hq).trans (congrArg F (by omega))) (fun q hq ↦ (hG q hq).trans (congrArg G (by omega)))]
  rw [← dots_add _ _ p 1]

/-- **A pair**: then the next one, or done. -/
theorem s688 (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {p : Nat} {st : MachineState}
    (hA : AtD k (cx A m) c688' (P688 A F G m p) st) :
    Eventually tr (fun st ↦ AtD k (cx A m) c757 (P757 A F G m) st ∨ AtD k (cx A m) c688' (P688 A F G m (p + 1)) st) st := by
  obtain ⟨g, hA, hF, hG⟩ := names688 h hA
  have hP := hA.p
  have hn := h.lt
  have hpp := hP.hp
  have hR := regs2 h hA.fixed (B := c688) hP.g18 (sz := 48) (by omega) (by decide) hP.g210 hP.g211 (by decide +kernel)
  have v209 : (Sym.var 209).eval (c688.envAt k g st.data) = BitVec.ofNat 64 (48 * p) := hP.g209
  have v210 : (Sym.var 210).eval (c688.envAt k g st.data) = _ := hP.g210
  have v211 : (Sym.var 211).eval (c688.envAt k g st.data) = _ := hP.g211
  have v49 : (Sym.var 49).eval (c688.envAt k g st.data) = BitVec.ofNat 64 (48 * (A.n / 2 % 8)) := hP.g49
  have vz := nv_not (nv_eq v49 (nv_add (nv_lit 48) v209) (by omega) (by omega))
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) w688 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : ¬ 48 * (A.n / 2 % 8) = 48 + 48 * p := of_decide_eq_true (vz.symm.trans hc.1)
    have hv := v688_688
    simp only [Bool.and_eq_true] at hv
    have g2 : gOf g688_688 (c688.envAt k g st.data) 210 = A.fp + BitVec.ofNat 64 (384 * (A.n / 16) + 48 * (p + 1)) :=
      (valsC_get hv.1 (by simp [ad])).trans ((pv_add v210 (nv_lit 48)).trans (by rw [Nat.add_assoc, Nat.mul_succ]))
    have g3 : gOf g688_688 (c688.envAt k g st.data) 211 = A.bp + BitVec.ofNat 64 (384 * (A.n / 16) + 48 * (p + 1)) :=
      (valsC_get hv.1 (by simp [ad])).trans ((pv_add v211 (nv_lit 48)).trans (by rw [Nat.add_assoc, Nat.mul_succ]))
    have g9 : gOf g688_688 (c688.envAt k g st.data) 209 = BitVec.ofNat 64 (48 * (p + 1)) :=
      (valsC_get hv.1 (by simp [ad])).trans ((nv_add (nv_lit 48) v209).trans (num_eq (by omega)))
    have g7 := (valsC_same (env := c688.envAt k g st.data) hv.1 (j := 47) (by simp [same])).trans hP.g47
    have g8 := (valsC_same (env := c688.envAt k g st.data) hv.1 (j := 48) (by simp [same])).trans hP.g48
    have h18 := (valsC_same (env := c688.envAt k g st.data) hv.1 (j := 18) (by simp [same])).trans hP.g18
    refine (next (B := c688') (P' := P688 A F G m (p + 1)) h hA hR hm hpc k688_688 (by decide +kernel) hP.keep (fun hf' ↦ regs2 h hf' h18 (sz := 48) (by omega) (by decide) g2 g3 (by decide +kernel)) (fun q hq ↦ ?_) fun hK' ↦
      { keep := hK', g18 := h18, hp := by omega, g47 := g7, g48 := g8, g210 := g2, g211 := g3, g209 := g9,
        g49 := (valsC_same hv.1 (by simp [same])).trans hP.g49,
        acc := fun i hi ↦ (accC_get hv.2 hi).trans (hP.acc i hi), tail := fun i hi ↦ ?_ }).monoR fun _ h ↦ .inr h
    · have hq' : q ∈ [(ad (.var 47) (.var 209), 3, (40 : Int)), (ad (.var 48) (.var 209), 4, 40)] := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact alias_eq (pv_add g7 g9) g2 (by push_cast; omega)
      · exact alias_eq (pv_add g8 g9) g3 (by push_cast; omega)
    · obtain ⟨l, hl', he⟩ := endC_sound tailTab hi
      rw [← pair_acc hP hF hG hi, ← he]
      exact tabOf_sound (env := c688.envAt k g st.data) look_nil hl'
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : 48 * (A.n / 2 % 8) = 48 + 48 * p := Decidable.not_not.mp (of_decide_eq_false (vz.symm.trans hc.1))
    have h18 := (valsC_same (env := c688.envAt k g st.data) v688_757 (j := 18) (by simp [same])).trans hP.g18
    refine (next (B := c757) (P' := P757 A F G m) h hA hR hm hpc k688_757 (by decide +kernel) hP.keep (fun hf' ↦ regs1 h hf' h18 (by decide +kernel)) (fun q hq ↦ by cases hq) fun hK' ↦
      ⟨⟨hK', h18⟩, fun i hi ↦ ?_⟩).monoR fun _ h ↦ .inl h
    obtain ⟨l, hl', he⟩ := endC_sound lastTab hi
    refine (tabOf_sound (env := c688.envAt k g st.data) look_nil hl').trans ?_
    rw [he, den_addT, show den (limbN (inG (c688.envAt k g st.data).vars)) _ = _ from pair_acc hP hF hG hi, den1, limbN_g, show 100 + (96 + i) = 196 + i by omega, show (c688.envAt k g st.data).vars (196 + i) = _ from hP.acc i hi, ← half_sxor, dots_add]
    rw [show 8 * (A.n / 16) + (p + 1) = A.n / 2 by omega]

/-- **The pairs from pair `p` on.** -/
theorem allPairs (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) : ∀ (r p : Nat), p + r = A.n / 2 % 8 → ∀ {st : MachineState},
    AtD k (cx A m) c688' (P688 A F G m p) st → Eventually tr (AtD k (cx A m) c757 (P757 A F G m)) st
  | 0, p, hr, st, ⟨g, hA⟩ => by have := hA.p.hp; omega
  | r + 1, p, hr, st, hA => Eventually.bindR (s688 hp h hl hA) fun _ hA ↦ hA.elim (.done _) fun hA ↦ allPairs hp h hl r (p + 1) (by omega) hA

/-! ## The return -/

omit [Host] in
theorem out_ok : ((List.range 12).all fun i ↦ wordOk [] [] c757.toCut c757.toCut w757.S0 ⟨1, 8 * i, 8, .var (196 + i)⟩) = true := by decide +kernel

/-- **The return**: the sums are written. -/
theorem s757 (hp : Placed WhirAdjacentDots.code k) (h : DotsPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState} (hA : AtD k (cx A m) c757 (P757 A F G m) st) :
    Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ DotsPost A F G m st.data) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hR := regs1 h hA.fixed (B := c757) hP.g18 (by decide +kernel)
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) w757 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc kX
  have hw : writesWithin w757.S0 dirtyO = true := by
    have := kX; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  have hK := (leafX (lf := dirtyO) (good h) hA hR hm hw (show limC 920 c757 dirtyO dirtyO = true by decide +kernel)).1 hP.keep
  refine .done _ ⟨e1, e2, fun i hi ↦ ?_, hK.2.mono fun q hq ↦ hq.symm, e3, hK.1⟩
  have hv : GOk [] [] (c757.envAt k g st.data) g := fun _ _ ↦ rfl
  obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := c757.toCut) (d' := st.data) (ret' := (Host.addrOf (k + c757.ret)).toBitVec) hv hm
    (List.all_eq_true.mp out_ok (i / 8) (List.mem_range.mpr (by omega)))
  have hb0 : A.out = b := ((hA.fixed.regs .rdi).trans h.rdi).symm.trans hb
  have := hby (i % 8) (by show i % 8 < 8; omega)
  rw [← hb0] at this
  rw [sumsByte_eq _ hi, ← hP.acc (i / 8) (by omega)]
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  exact this

public section

omit [Host] in
/-- **`adjacent_dots` meets its contract**, within any step relation that takes its confined steps. -/
theorem dotsRun [Host] : DotsRun := by
  intro k hp tr A F G m h hl
  have hl : Lift tr (cx A m).Rd (cx A m).Wr := hl
  have fin : ∀ {st : MachineState}, AtD k (cx A m) c664 (P664 A F G m) st → Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ DotsPost A F G m st.data) st :=
    fun hA ↦ Eventually.bindR (s664 hp h hl hA) fun _ hA ↦ hA.elim (s757 hp h hl) fun hA ↦ Eventually.bindR (allPairs hp h hl _ 0 (Nat.zero_add _) hA) fun _ ↦ s757 hp h hl
  exact Eventually.bindR (sE hp h hl) fun _ hA ↦ hA.elim (fun hA ↦ fin hA.2) fun hA ↦ Eventually.bindR (allBlocks hp h hl _ 0 (Nat.zero_add _) hA) fun _ ↦ fin

#guard_axioms dotsRun

end

end ProverX64V3Clmul.Whir.AdjacentDots
