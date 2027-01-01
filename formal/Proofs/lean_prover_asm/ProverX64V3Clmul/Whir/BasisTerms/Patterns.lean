module

public import ProverX64V3Clmul.Whir.BasisTerms.PatFacts

/-!
# `Terms::lift`'s blocks: the patterns

Eight elements at a time, the sum over the patterns of their table's entries times their weight on the block. The code looks for the first pattern whose weight is not zero, whose
products start the sums; it adds the products of each later one; it reduces the sums and stores them. With no such pattern it stores zeros.

- `Qi`, `Qg`, `Qp`: pattern `i` while none was live, its weight a region, its eight entries a region. `Qa`: it is in the sums. `Qj`, `Qm`, `Qd`: the same for a later one.
- `Sums`: the unreduced sums are those of the first `j` patterns.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (red red_xor)

@[expose] public section

/-- The place of pattern `i`'s weight on block `h`, and of the words of its entry. -/
def wp (A : BasisTermsAt) (D : Dat) (h i : Nat) : BitVec 64 := A.gb + BitVec.ofNat 64 (24 * (D.tabs.length * h + i))
def pw (A : BasisTermsAt) (i : Nat) : BitVec 64 := A.pp + BitVec.ofNat 64 (120 * i + 56)

/-- **The unreduced sums** of the first `j` patterns on the eight elements `k`. -/
def Sums (D : Dat) (h k j : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ e < 8, ∀ l < 3, red (g (100 + 6 * e + 2 * l)) (g (100 + 6 * e + 2 * l + 1)) = limb (D.pat h (8 * k + e) j) l

def Qi (A : BasisTermsAt) (D : Dat) (h k i : Nat) (g : Nat → BitVec 64) : Prop :=
  Qe A h k g ∧ i ≤ D.tabs.length ∧ (∀ e < 8, D.pat h (8 * k + e) i = 0) ∧ g 57 = BitVec.ofNat 64 i ∧ g 58 = wp A D h i - BitVec.ofNat 64 24 ∧
    g 59 = pw A i + BitVec.ofNat 64 128 ∧ g 44 = wp A D h i + BitVec.ofNat 64 24

def Qg (A : BasisTermsAt) (D : Dat) (h k i : Nat) (g : Nat → BitVec 64) : Prop := Qi A D h k i g ∧ i < D.tabs.length ∧ g 45 = wp A D h i ∧ g 46 = pw A i

def Qp (A : BasisTermsAt) (D : Dat) (h k i : Nat) (g : Nat → BitVec 64) : Prop :=
  Qg A D h k i g ∧ g 62 = A.tb i + BitVec.ofNat 64 (192 * k) ∧ g 47 = wp A D h i

def Qa (A : BasisTermsAt) (D : Dat) (h k i : Nat) (g : Nat → BitVec 64) : Prop :=
  Qe A h k g ∧ i < D.tabs.length ∧ g 57 = BitVec.ofNat 64 i ∧ g 59 = pw A i + BitVec.ofNat 64 128 ∧ g 44 = wp A D h i + BitVec.ofNat 64 24 ∧ Sums D h k (i + 1) g

/-- The walk over the later patterns, at pattern `j`, the sums those of `j'` of them. -/
def Qn (A : BasisTermsAt) (D : Dat) (h k j j' : Nat) (g : Nat → BitVec 64) : Prop :=
  Qe A h k g ∧ j < D.tabs.length ∧ g 63 = BitVec.ofNat 64 (D.tabs.length - j) ∧ g 59 = pw A j + BitVec.ofNat 64 8 ∧ g 44 = wp A D h j ∧ Sums D h k j' g

def Qj (A : BasisTermsAt) (D : Dat) (h k j : Nat) (g : Nat → BitVec 64) : Prop := Qn A D h k j j g ∧ g 45 = wp A D h j ∧ g 46 = pw A j
def Qm (A : BasisTermsAt) (D : Dat) (h k j : Nat) (g : Nat → BitVec 64) : Prop := Qj A D h k j g ∧ g 62 = A.tb j + BitVec.ofNat 64 (192 * k)

def Qv (A : BasisTermsAt) (D : Dat) (h k : Nat) (g : Nat → BitVec 64) : Prop := Qe A h k g ∧ Sums D h k D.tabs.length g
def Qo (A : BasisTermsAt) (D : Dat) (h k : Nat) (g : Nat → BitVec 64) : Prop :=
  Qe A h k g ∧ ∀ e < 8, ∀ l < 3, g (200 + 3 * e + l) = limb (D.pat h (8 * k + e) D.tabs.length) l

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : BasisTermsAt} {D : Dat} {nB : Nat} {N : New} {c : Claim}
  {m : MachineData} {S h q i j a e : Nat} {dT : DataMem} {B : Cut2} {Q : (Nat → BitVec 64) → Prop} {M : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-! ## Regions -/

/-- **The locals and `n` elements of the block.** -/
theorem own_out (R : Rn tr rt k A D nB N c m S) (hst : c.start ≤ h) (hh : h < c.stop) (h42 : g 42 = locP m) {x n j : Nat} (hn : 0 < n) (hx : x + n ≤ 1024)
    (hj : g j = ent A (1024 * h + x)) :
    WrReg (Xc A D nB N c m S) (g j) (24 * n) ∧ Own L.F (Xc A D nB N c m S) (loc ++ [(j, 24 * n)]) g := by
  obtain ⟨-, a2, a3, -⟩ := nums R.h hh
  have hw : WrReg (Xc A D nB N c m S) (g j) (24 * n) := by
    rw [hj]
    exact out_reg (x := Xc A D nB N c m S) rfl R.h.inv.fits hst hh (by rw [show (jobN A D nB N).lo h = 1024 * h from a2]; omega)
      (by rw [show (jobN A D nB N).lo (h + 1) = 1024 * h + 1024 from a3]; omega) hn
  have hl := own_loc R.h R.hS h42
  refine ⟨hw, ⟨fun p hp ↦ ?_, ?_⟩⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact .inr (hl.1 p hp)
    · obtain rfl := List.mem_singleton.mp hp; exact .inl hw
  · simp only [loc, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true,
      List.Pairwise.nil, and_true]
    refine apart_of (by decide) (by omega) fun i hi j' hj' e ↦ ?_
    have h1 := (hl.1 (42, locN) (by simp [loc])).2.2 i hi
    have h2 := (hw.2.2 j' hj').out
    have h1 : (rspOf m).toNat - S ≤ (g 42 + BitVec.ofNat 64 i).toNat ∧ (g 42 + BitVec.ofNat 64 i).toNat + 48 < (rspOf m).toNat := h1
    rw [show g 42 + BitVec.ofNat 64 i = _ from e] at h1
    exact R.h.off _ ((R.h.scrR _).2 ⟨h1.1, by show _ < (rspOf m).toNat + 8; omega⟩) (.inr h2)

/-- **What the claim reads stays** over an edge. -/
theorem reads_keep (R : Rn tr rt k A D nB N c m S) {P : (Nat → BitVec 64) → MachineData → Prop} {rx ws more : List (Nat × Nat)}
    (hA : At2 k m L.F ((Xc A D nB N c m S).Out L.F) noH B P g st) (hs : ShapeL L rx (ws ++ more) B) (hw : Own L.F (Xc A D nB N c m S) ws g) {T : SState}
    (hm : Match (B.envAt k g st.data) T st'.data) {σ : List (Nat × Sym)} {B' : Cut2} (hok : edgeS L rx ws σ B B' T = true) {p : BitVec 64}
    (hp : (jobN A D nB N).Reads p) : st'.data.dmem.get? p = st.data.dmem.get? p := by
  simp only [edgeS, Bool.and_eq_true] at hok
  refine hm.sameOutside_within hA.wf (edgeOkF_lim hok.1.1) p fun hl ↦ ?_
  rcases lim_ownP R.h hs hA.fixed hl with ⟨h1, -⟩ | ⟨z, hz, i, hi, e⟩
  · exact R.h.off _ (LibcWitness.scratch_scratchRet h1) (.inl hp)
  · rw [e] at hp
    rcases hw.byte hz hi with h1 | h1
    · exact R.h.inv.apart _ h1.out hp
    · have h1 : (rspOf m).toNat - S ≤ (g z.1 + BitVec.ofNat 64 i).toNat ∧ (g z.1 + BitVec.ofNat 64 i).toNat + 48 < (rspOf m).toNat := h1
      exact R.h.off _ ((R.h.scrR _).2 ⟨h1.1, by show _ < (rspOf m).toNat + 8; omega⟩) (.inl hp)

/-- So the job's data is still there. -/
theorem src_keep (R : Rn tr rt k A D nB N c m S) {rx ws more : List (Nat × Nat)} (hA : At k A D nB N c m S B dT a e Q M g st) (hs : ShapeL L rx (ws ++ more) B)
    (hw : Own L.F (Xc A D nB N c m S) ws g) {T : SState} (hm : Match (B.envAt k g st.data) T st'.data) {σ : List (Nat × Sym)} {B' : Cut2}
    (hok : edgeS L rx ws σ B B' T = true) : (jobN A D nB N).Src st'.data.dmem :=
  R.h.ok.src _ _ hA.p.1.inv.src fun _ hp ↦ reads_keep R hA hs hw hm hok (.inr hp)

/-- The regions of pattern `i`: its weight, its entry's words, its eight table entries. -/
theorem rx_g (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hi : i < D.tabs.length) (h45 : g 45 = wp A D h i) (h46 : g 46 = pw A i) :
    ∀ p ∈ [(45, 24), (46, 16)], RdReg (Xc A D nB N c m S) (g p.1) p.2 := fun p hp ↦ by
  obtain ⟨a1, -⟩ := nums R.h hh
  rcases List.mem_cons.mp hp with rfl | hp
  · simp only [h45]
    have := wt_lt R.h.inv.src a1 hi
    have hl : (D.gs.flatMap E.toBytes).length = 24 * D.gs.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
    exact blk_reg R.h mem_gs (by rw [hl]; omega) (by decide)
  · obtain rfl := List.mem_singleton.mp hp
    simp only [h46]
    exact obj_reg R.h (mem_pp hi) (Nat.zero_lt_succ _)

theorem rx_p (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hi : i < D.tabs.length) (hq : q < 128) (h45 : g 45 = wp A D h i) (h46 : g 46 = pw A i)
    (h62 : g 62 = A.tb i + BitVec.ofNat 64 (192 * q)) : ∀ p ∈ [(45, 24), (46, 16), (62, 192)], RdReg (Xc A D nB N c m S) (g p.1) p.2 := fun p hp ↦ by
  rcases List.mem_append.mp (show p ∈ [(45, 24), (46, 16)] ++ [(62, 192)] from hp) with hp | hp
  · exact rx_g R hh hi h45 h46 p hp
  · obtain rfl := List.mem_singleton.mp hp
    simp only [h62]
    have hz : (D.tab i).size = 1024 := R.h.inv.src.2.2.2.2.tabs i hi
    exact blk_reg R.h (mem_tb hi) (by rw [planar_length, hz]; omega) (by decide)

/-! ## Looking for a live pattern -/

/-- **From eight elements to the first pattern.** -/
theorem t_f (R : Rn tr rt k A D nB N c m S) (hst : c.start ≤ h) (hh : h < c.stop) (hA : At k A D nB N c m S cT dT a e (Qe A h q) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cF dT a e (Qi A D h q 0) noM g' st') st := by
  obtain ⟨⟨⟨h50, h51, -⟩, -, -⟩, hq, h54, -⟩ := hA.p.1.q
  have hQ := hA.p.1.q
  obtain ⟨a1, -⟩ := nums R.h hh
  have hown := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [] loc cT := ⟨rfl, rfl, rfl, rfl⟩
  have g37 : g 37 = BitVec.ofNat 64 D.tabs.length := hA.p.1.con 37 (by decide) (by decide)
  have g39 : g 39 = BitVec.ofNat 64 D.gs.length := hA.p.1.con 39 (by decide) (by decide)
  have g38 : g 38 = A.gb := hA.p.1.con 38 (by decide) (by decide)
  have g36 : g 36 = A.pp := hA.p.1.con 36 (by decide) (by decide)
  have hgl : D.gs.length = nB * D.tabs.length := R.h.inv.src.2.2.2.2.gs
  have hle : D.tabs.length * h + D.tabs.length ≤ D.gs.length := by
    rw [hgl, Nat.mul_comm nB, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ a1
  have hlt : D.gs.length < 2 ^ 64 := LibcWitness.WordAt.lt64 ((obj R.h (mem_head 3 (by decide))).2 1 (Nat.le_of_ble_eq_true rfl))
  have em : (Sym.bin .mul .W64 (.var 37) (.var 50)).eval (cT.envAt k g st.data) = BitVec.ofNat 64 (D.tabs.length * h) := by
    show BinOp.apply .mul .W64 (g 37) (g 50) = _
    rw [g37, h50, mul64, nmul]
  have es : (Sym.bin .sub .W64 (.var 39) (.bin .mul .W64 (.var 37) (.var 50))).eval (cT.envAt k g st.data) = BitVec.ofNat 64 (D.gs.length - D.tabs.length * h) := by
    show BinOp.apply .sub .W64 (g 39) ((Sym.bin .mul .W64 (.var 37) (.var 50)).eval (cT.envAt k g st.data)) = _
    rw [em, g39, sub64, nsub (by omega)]
  have v37 : Sym.eval (cT.envAt k g st.data) (.var 37) = BitVec.ofNat 64 D.tabs.length := g37
  have v39 : Sym.eval (cT.envAt k g st.data) (.var 39) = BitVec.ofNat 64 D.gs.length := g39
  have z1 : (SBool.cmp .ult .W64 (.var 39) (.bin .mul .W64 (.var 37) (.var 50))).eval (cT.envAt k g st.data) = false := by
    rw [ev_ult, em, v39, toNat_ofNat_of hlt, toNat_ofNat_of (by omega)]; exact decide_eq_false (by omega)
  have z2 : (SBool.and (.not (.cmp .ult .W64 (.var 37) (.bin .sub .W64 (.var 39) (.bin .mul .W64 (.var 37) (.var 50)))))
      (.not (.cmp .eq .W64 (.var 37) (.bin .sub .W64 (.var 39) (.bin .mul .W64 (.var 37) (.var 50)))))).eval (cT.envAt k g st.data) = false := by
    show (!SBool.eval _ _ && !SBool.eval _ _) = false
    rw [ev_ult, ev_eq, es, v37, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    rcases Nat.lt_or_ge D.tabs.length (D.gs.length - D.tabs.length * h) with h1 | h1
    · rw [decide_eq_true h1]; rfl
    · rw [show D.gs.length - D.tabs.length * h = D.tabs.length by omega, decide_eq_true rfl, Bool.not_true, Bool.and_false]
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown.own wT ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd (z1.symm.trans hcd.1) Bool.false_ne_true, fun st' ⟨_, hcd, _⟩ ↦ absurd (z2.symm.trans hcd.1) Bool.false_ne_true,
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have e0 : (add (.var 38) (.bin .mul .W64 (.var 37) (.var 51))).eval (cT.envAt k g st.data) = wp A D h 0 := by
    show BinOp.apply .add .W64 (g 38) (BinOp.apply .mul .W64 (g 37) (g 51)) = _
    rw [g37, g38, h51, mul64, add64, nmul, wp]; congr 2
    rw [Nat.add_zero, Nat.mul_left_comm]
  have hQ' : Qi A D h q 0 (gOf σTF (cT.envAt k g st.data)) := by
    refine ⟨hQ, Nat.zero_le _, fun _ _ ↦ rfl, rfl, ?_, ?_, ?_⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 24)) ((add (.var 38) (.bin .mul .W64 (.var 37) (.var 51))).eval (cT.envAt k g st.data)) = _
      rw [e0, add64]; bv_omega
    · show BinOp.apply .add .W64 (g 36) (BitVec.ofNat 64 184) = _
      rw [g36, add64, pw, add_ofNat_add]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) ((add (.var 38) (.bin .mul .W64 (.var 37) (.var 51))).eval (cT.envAt k g st.data)) = _
      rw [e0, add64, BitVec.add_comm]
  exact .done _ ⟨_, stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eTF hown.1 (by simp)
    (own_out (g := gOf σTF (cT.envAt k g st.data)) (j := 54) (n := 8) (x := 8 * q) R hst hh (by have h := g42 hA; exact h) (by decide) (by omega) h54).2 (fun p hp ↦ by
      obtain rfl := List.mem_singleton.mp hp; exact (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq) hQ' trivial⟩

/-! ## A pattern's words -/

omit [Host] in
theorem wp_succ (A : BasisTermsAt) (D : Dat) (h i : Nat) : wp A D h (i + 1) = wp A D h i + BitVec.ofNat 64 24 := by
  rw [wp, wp, add_ofNat_add]; congr 2

omit [Host] in
theorem pw_succ (A : BasisTermsAt) (i : Nat) : pw A (i + 1) = pw A i + BitVec.ofNat 64 120 := by
  rw [pw, pw, add_ofNat_add]; congr 2

/-- **A weight is zero when its three words are.** -/
theorem wt_words (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hi : i < D.tabs.length) {env : Env} (hs : (jobN A D nB N).Src env.mem0) {r : Nat}
    (hb : env.base r = wp A D h i) {l : Nat} (hl : l < 3) : env.load r (8 * l) 8 = limb (D.wt h i) l := by
  obtain ⟨a1, -⟩ := nums R.h hh
  have := load_limb (gs_at hs) hb (i := 0) (by have := wt_lt hs a1 hi; omega) hl
  rwa [Nat.mul_zero, Nat.zero_add] at this

/-- **The entry's words**: the table's place, and its length in eights. -/
theorem pat_words {env : Env} (hi : i < D.tabs.length) (hs : (jobN A D nB N).Src env.mem0) {r : Nat} (hb : env.base r = pw A i) :
    env.load r 0 8 = A.tb i ∧ env.load r 8 8 = BitVec.ofNat 64 128 := by
  have h2 := (hs.1 _ (mem_pp (A := A) hi)).2
  exact ⟨load_word (v := A.tb i) (by rw [hb]; rfl) (h2 0 (Nat.le_of_ble_eq_true rfl)), load_word (v := BitVec.ofNat 64 128) (by rw [hb]; rfl) (h2 1 (Nat.le_of_ble_eq_true rfl))⟩

/-- The place of the eight entries `q` of the table, as the code computes it. -/
theorem tabX_eval {env : Env} (hi : i < D.tabs.length) (hs : (jobN A D nB N).Src env.mem0) (hb : env.base 14 = pw A i) (h55 : env.vars 55 = BitVec.ofNat 64 q) :
    tabX.eval env = A.tb i + BitVec.ofNat 64 (192 * q) := by
  show BinOp.apply .add .W64 (env.load 14 0 8) ((shl (x3 (.var 55)) 6).eval env) = _
  rw [(pat_words hi hs hb).1, shl_eval (by decide) (x3_eval (show (Sym.var 55).eval env = _ from h55)), add64]; congr 2; omega

/-- A table's eights are aligned. -/
theorem tab_align (R : Rn tr rt k A D nB N c m S) (hi : i < D.tabs.length) (hq : q < 128) : (A.tb i + BitVec.ofNat 64 (192 * q)).toNat % 2 ^ 5 = 0 := by
  have h1 : (A.tb i).toNat % 32 = 0 := R.h.inv.src.2.2.2.1 i hi
  have hz : (D.tab i).size = 1024 := R.h.inv.src.2.2.2.2.tabs i hi
  have h2 := (blk R.h (mem_tb hi)).1
  simp only at h2
  rw [planar_length, hz] at h2
  rw [toNat_off h2 (by omega)]; omega

/-- The three tests of a weight. -/
theorem wt_zero (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hi : i < D.tabs.length) {env : Env} (hs : (jobN A D nB N).Src env.mem0)
    (hb : env.base 13 = wp A D h i) (h0 : (SBool.cmp .eq .W64 (.load 13 16 8) (.lit 0)).eval env = true)
    (h1 : (SBool.not (.cmp .eq .W64 (.load 13 8 8) (.lit 0))).eval env = false) (h2 : (SBool.not (.cmp .eq .W64 (.load 13 0 8) (.lit 0))).eval env = false) :
    D.wt h i = 0 := by
  have z : ∀ {o : Nat}, (SBool.cmp .eq .W64 (.load 13 o 8) (.lit 0)).eval env = true → env.load 13 o 8 = 0 := fun h ↦ by rw [ev_eq] at h; exact of_decide_eq_true h
  have n : ∀ {b : SBool}, (SBool.not b).eval env = false → b.eval env = true := fun {b} h ↦ by
    have h : (!b.eval env) = false := h
    simpa using h
  refine limb_ext fun l hl ↦ ?_
  rw [← wt_words R hh hi hs hb hl, limb_zero]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · exact z (n h2)
  · exact z (n h1)
  · exact z h0

/-- **The products of pattern `i`'s entries and its weight.** -/
theorem prod_of (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hi : i < D.tabs.length) (hq : q < 128) {env : Env} (hs : (jobN A D nB N).Src env.mem0)
    (h13 : env.base 13 = wp A D h i) (h15 : env.base 15 = A.tb i + BitVec.ofNat 64 (192 * q)) {e l : Nat} (he : e < 8) (hl : l < 3) :
    red ((net l cl (tW e) gW).eval env) ((net l ch (tW e) gW).eval env) = limb (D.wt h i * (D.tab i).getD (8 * q + e) 0) l := by
  rw [mul_comm]
  refine net_red (r := tW e) (d := gW) (fun l hl ↦ ?_) (fun l hl ↦ wt_words R hh hi hs h13 hl) hl
  exact load_word (by rw [h15, add_ofNat_add]) (tab_at hs hi hq he hl)

/-- **A pattern is looked at, or none was live.** -/
theorem f_g (R : Rn tr rt k A D nB N c m S) (hst : c.start ≤ h) (hh : h < c.stop) (hi : i < D.tabs.length) (hA : At k A D nB N c m S cF dT a e (Qi A D h q i) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cG dT a e (Qg A D h q i) noM g' st') st := by
  have hQ := hA.p.1.q
  obtain ⟨hE, hle, -, h57, h58, h59, h44⟩ := hA.p.1.q
  obtain ⟨-, hq, h54, h55, -⟩ := hE
  obtain ⟨hw, hown⟩ := own_out (n := 8) (x := 8 * q) R hst hh (g42 hA) (by decide) (by omega) h54
  have hl := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [] (loc ++ [(54, 192)]) cF := ⟨rfl, rfl, rfl, rfl⟩
  have g37 : g 37 = BitVec.ofNat 64 D.tabs.length := hA.p.1.con 37 (by decide) (by decide)
  have g36 : g 36 = A.pp := hA.p.1.con 36 (by decide) (by decide)
  have hlt : D.tabs.length < 2 ^ 64 := LibcWitness.WordAt.lt64 ((obj R.h (mem_head 4 (by decide))).2 0 (Nat.le_of_ble_eq_true rfl))
  have hz : (SBool.cmp .eq .W64 (.var 37) (.var 57)).eval (cF.envAt k g st.data) = false := by
    rw [ev_eq]
    exact decide_eq_false fun h ↦ by
      have h : g 37 = g 57 := h
      rw [g37, h57] at h; have := ofNat_inj hlt (by omega) h; omega
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown wF ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd (hz.symm.trans hcd.2.1) Bool.false_ne_true, fun st' ⟨_, hcd, _⟩ ↦ absurd (hz.symm.trans hcd.2.1) Bool.false_ne_true,
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hQ' : Qg A D h q i (gOf σFG (cF.envAt k g st.data)) := by
    refine ⟨hQ, hi, ?_, ?_⟩
    · show BinOp.apply .add .W64 (g 58) (BitVec.ofNat 64 24) = _
      rw [h58, add64]; bv_omega
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 36) (BitVec.ofNat 64 56)) (BinOp.apply .mul .W64 (g 57) (BitVec.ofNat 64 120)) = _
      rw [g36, h57, mul64, nmul, add64, add64, add_ofNat_add, pw]; congr 2; omega
  exact .done _ ⟨_, stepP (more := [(54, 192)]) (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eFG hl.1
    (rx_g R hh hi hQ'.2.2.1 hQ'.2.2.2) (own_out (g := gOf σFG (cF.envAt k g st.data)) (j := 54) (n := 8) (x := 8 * q) R hst hh (by have h := g42 hA; exact h) (by decide) (by omega) h54).2
    (fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (BitVec.add_zero _).symm
      have e45 : gOf σFG (cF.envAt k g st.data) 45 = wp A D h i := hQ'.2.2.1
      rcases List.mem_cons.mp hp with rfl | hp
      · show g 58 = gOf σFG (cF.envAt k g st.data) 45 + BitVec.ofInt 64 (-24)
        rw [h58, e45]; bv_omega
      · obtain rfl := List.mem_singleton.mp hp
        show g 44 = gOf σFG (cF.envAt k g st.data) 45 + BitVec.ofInt 64 24
        rw [h44, e45]; rfl) (fun _ hq ↦ by cases hq) hQ' trivial⟩

/-- **The pattern is live, or the next one is looked at.** -/
theorem g_next (R : Rn tr rt k A D nB N c m S) (hst : c.start ≤ h) (hh : h < c.stop) (hA : At k A D nB N c m S cG dT a e (Qg A D h q i) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cF dT a e (Qi A D h q (i + 1)) noM g' st' ∨ At k A D nB N c m S cP dT a e (Qp A D h q i) noM g' st') st := by
  have hQ := hA.p.1.q
  obtain ⟨⟨hE, hle, h0, h57, h58, h59, h44⟩, hi, h45, h46⟩ := hA.p.1.q
  obtain ⟨-, hq, h54, h55, -⟩ := hE
  obtain ⟨hw, hown⟩ := own_out (n := 8) (x := 8 * q) R hst hh (g42 hA) (by decide) (by omega) h54
  have hl := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [(45, 24), (46, 16)] (loc ++ [(54, 192)]) cG := ⟨rfl, rfl, rfl, rfl⟩
  have hsrc := hA.p.1.inv.src
  have g36 : g 36 = A.pp := hA.p.1.con 36 (by decide) (by decide)
  have live : ∀ {st' : MachineState} {T : SState}, Match (cG.envAt k g st.data) T st'.data → st'.pc = Host.addrOf (k + cP.i) → edgeS L [(45, 24), (46, 16)] loc σGP cG cP T = true →
      Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cF dT a e (Qi A D h q (i + 1)) noM g' st' ∨ At k A D nB N c m S cP dT a e (Qp A D h q i) noM g' st') st' := by
    intro st' T hm hpc hok
    have hQ' : Qp A D h q i (gOf σGP (cG.envAt k g st.data)) := by
      refine ⟨hQ, tabX_eval (env := cG.envAt k g st.data) hi hsrc h46 h55, ?_⟩
      show BinOp.apply .add .W64 (g 58) (BitVec.ofNat 64 24) = _
      rw [h58, add64]; bv_omega
    have hsrc' := src_keep (more := [(54, 192)]) R hA hs hl.own hm hok
    refine .done _ ⟨_, .inr (stepP (more := [(54, 192)]) (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc hok hl.1
      (rx_p R hh hi hq h45 h46 hQ'.2.1) (own_out (g := gOf σGP (cG.envAt k g st.data)) (j := 54) (n := 8) (x := 8 * q) R hst hh (by have h := g42 hA; exact h) (by decide) (by omega) h54).2
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) hQ' trivial)⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact (BitVec.add_zero _).symm
      rcases List.mem_cons.mp hp with rfl | hp
      · show gOf σGP (cG.envAt k g st.data) 47 = g 45 + BitVec.ofInt 64 0
        rw [hQ'.2.2, h45]; exact (BitVec.add_zero _).symm
      rcases List.mem_cons.mp hp with rfl | hp
      · show BinOp.apply .add .W64 (g 36) (BinOp.apply .mul .W64 (g 57) (BitVec.ofNat 64 120)) = g 46 + BitVec.ofInt 64 (-56)
        rw [g36, h57, h46, mul64, nmul, add64, pw, ← add_ofNat_add, Nat.mul_comm i]; bv_omega
      · obtain rfl := List.mem_singleton.mp hp
        refine (tabX_eval (env := cP.envAt k (gOf σGP (cG.envAt k g st.data)) st'.data) hi hsrc' h46 h55).trans ?_
        show _ = gOf σGP (cG.envAt k g st.data) 62 + BitVec.ofInt 64 0
        rw [hQ'.2.1]; exact (BitVec.add_zero _).symm
    · obtain rfl := List.mem_singleton.mp hp
      exact align_ok (k := 5) (by decide) (by show (gOf σGP (cG.envAt k g st.data) 62).toNat % _ = 0; rw [hQ'.2.1]; exact tab_align R hi hq)
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (rx_g R hh hi h45 h46) hown wG ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ live hm hpc eGP, fun st' ⟨hm, _, hpc⟩ ↦ live hm hpc eGP1, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ live hm hpc eGP2, trivial⟩
  have hz := wt_zero R hh hi (env := cG.envAt k g st.data) hsrc h45 hcd.1 hcd.2.1 hcd.2.2.1
  have hQ' : Qi A D h q (i + 1) (gOf σGF (cG.envAt k g st.data)) := by
    refine ⟨hQ.1.1, hi, fun e he ↦ (pat_skip hz _).trans (h0 e he), ?_, ?_, ?_, ?_⟩
    · show BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 1) = _
      rw [h57, add64, nadd]
    · show BinOp.apply .add .W64 (g 58) (BitVec.ofNat 64 24) = _
      rw [h58, add64, wp_succ]; bv_omega
    · show BinOp.apply .add .W64 (g 59) (BitVec.ofNat 64 120) = _
      rw [h59, add64, pw_succ]; bv_omega
    · show BinOp.apply .add .W64 (g 44) (BitVec.ofNat 64 24) = _
      rw [h44, add64, wp_succ]
  exact .done _ ⟨_, .inl (stepP (more := [(54, 192)]) (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eGF hl.1 (by simp)
    (own_out (g := gOf σGF (cG.envAt k g st.data)) (j := 54) (n := 8) (x := 8 * q) R hst hh (by have h := g42 hA; exact h) (by decide) (by omega) h54).2 (fun p hp ↦ by
      obtain rfl := List.mem_singleton.mp hp; exact (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq) hQ' trivial)⟩

/-- **The code's table is aligned.** -/
theorem tab_ok (R : Rn tr rt k A D nB N c m S) (hG : g 18 = addrOf ".LCPI668_0") {C : Cut2} {d : MachineData} (hb : (C.envAt k g d).base 11 = g 18) :
    ((alignFact 11 32).1.eval (C.envAt k g d)).toNat < (alignFact 11 32).2 :=
  align_ok (k := 5) (by decide) (by rw [hb, hG]; exact R.h.inv.src.2.2.1)

/-- **The first products.** -/
theorem p_a (R : Rn tr rt k A D nB N c m S) (hst : c.start ≤ h) (hh : h < c.stop) (hA : At k A D nB N c m S cP dT a e (Qp A D h q i) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cA dT a e (Qa A D h q i) noM g' st') st := by
  obtain ⟨⟨⟨hE, hle, h0, h57, h58, h59, h44⟩, hi, h45, h46⟩, h62, h47⟩ := hA.p.1.q
  obtain ⟨hB, hq, h54, h55, h56⟩ := hE
  obtain ⟨hw, hown⟩ := own_out (n := 8) (x := 8 * q) R hst hh (g42 hA) (by decide) (by omega) h54
  have hl := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [(45, 24), (46, 16), (62, 192)] (loc ++ [(54, 192)]) cP := ⟨rfl, rfl, rfl, rfl⟩
  have hsrc := hA.p.1.inv.src
  have kp : ∀ j < 100, gOf σPA (cP.envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv σPA j).eval _ = _
    rw [keepPA j hj]; rfl
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (rx_p R hh hi hq h45 h46 h62) hown wP ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : (!(SBool.cmp .ult .W64 (.var 55) (.load 14 8 8)).eval (cP.envAt k g st.data)) = true := hcd.1
    rw [ev_ult, show Sym.eval (cP.envAt k g st.data) (.var 55) = _ from h55, show Sym.eval (cP.envAt k g st.data) (.load 14 8 8) = _ from
      (pat_words (r := 14) (env := cP.envAt k g st.data) hi hsrc h46).2, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide), decide_eq_true hq] at h1
    cases h1
  · have hQ' : Qa A D h q i (gOf σPA (cP.envAt k g st.data)) := by
      refine ⟨?_, hi, (kp 57 (by decide)).trans h57, (kp 59 (by decide)).trans h59, (kp 44 (by decide)).trans h44, fun e he l hl ↦ ?_⟩
      · simp only [Qe, Qk, Qh, kp 50 (by decide), kp 51 (by decide), kp 52 (by decide), kp 43 (by decide), kp 53 (by decide), kp 54 (by decide), kp 55 (by decide), kp 56 (by decide)]
        exact ⟨hB, hq, h54, h55, h56⟩
      · show red ((sv σPA (100 + 6 * e + 2 * l)).eval (cP.envAt k g st.data)) ((sv σPA (100 + 6 * e + 2 * l + 1)).eval (cP.envAt k g st.data)) = _
        rw [acEq_eval _ _ _ (netP e he l hl).1, acEq_eval _ _ _ (netP e he l hl).2, prod_of R hh hi hq (env := cP.envAt k g st.data) hsrc h45 h62 he hl, pat_succ, h0 e he, zero_add]
    exact .done _ ⟨_, stepP (more := [(54, 192)]) (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc ePA hl.1 (by simp)
      (own_loc R.h R.hS ((kp 42 (by decide)).trans (g42 hA))).own (fun _ hq ↦ by cases hq) (fun p hp ↦ by
        obtain rfl := List.mem_singleton.mp hp
        exact tab_ok R ((kp 18 (by decide)).trans (hA.p.1.con 18 (by decide) (by decide))) rfl) hQ' trivial⟩


/-! ## The later patterns -/

omit [Host] in
/-- **The sums stay** over an edge that sets ghosts below `100` only. -/
theorem Sums.keep [Kraken.Labels] {env : Env} {σ : List (Nat × Sym)} (hσ : ∀ p ∈ σ, p.1 < 100) {h k j : Nat} (hS : Sums D h k j env.vars) : Sums D h k j (gOf σ env) := by
  have kp : ∀ x, 100 ≤ x → gOf σ env x = env.vars x := fun x hx ↦ by
    have : σ.lookup x = none := List.lookup_eq_none_iff.mpr fun p hp ↦ by
      have h1 := hσ p hp
      exact beq_eq_false_iff_ne.mpr (show x ≠ p.1 from Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hx))
    show ((σ.lookup x).getD (.var x)).eval env = _
    rw [this]; rfl
  intro e he l hl
  rw [kp _ (by omega), kp _ (by omega)]
  exact hS e he l hl

theorem len_lt (R : Rn tr rt k A D nB N c m S) : D.tabs.length < 2 ^ 64 := LibcWitness.WordAt.lt64 ((obj R.h (mem_head 4 (by decide))).2 0 (Nat.le_of_ble_eq_true rfl))

/-- To the next pattern's weight, or to the reduction. -/
theorem a_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cA dT a e (Qa A D h q i) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (i + 1 < D.tabs.length ∧ At k A D nB N c m S cJ dT a e (Qj A D h q (i + 1)) noM g' st') ∨
      At k A D nB N c m S cV dT a e (Qv A D h q) noM g' st') st := by
  obtain ⟨hE, hi, h57, h59, h44, hS⟩ := hA.p.1.q
  have hl := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [] loc cA := ⟨rfl, rfl, rfl, rfl⟩
  have hlt := len_lt R
  have g37 : g 37 = BitVec.ofNat 64 D.tabs.length := hA.p.1.con 37 (by decide) (by decide)
  have hz : (SBool.cmp .eq .W64 (.var 37) (.bin .add .W64 (.var 57) (.lit 1))).eval (cA.envAt k g st.data) = decide (D.tabs.length = i + 1) := by
    rw [ev_eq]
    show decide (g 37 = BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 1)) = _
    rw [g37, h57, add64, nadd]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj hlt (by omega) h, fun h ↦ by rw [h]⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hl.own wA ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : (!(SBool.cmp .eq .W64 (.var 37) (.bin .add .W64 (.var 57) (.lit 1))).eval (cA.envAt k g st.data)) = true := hcd.1
    rw [hz] at h1
    have h1 : ¬ D.tabs.length = i + 1 := by simpa using h1
    have hi' : i + 1 < D.tabs.length := by omega
    have hQ' : Qj A D h q (i + 1) (gOf σAJ (cA.envAt k g st.data)) := by
      refine ⟨⟨hE, hi', ?_, ?_, h44.trans (wp_succ ..).symm, Sums.keep (env := cA.envAt k g st.data) (by decide) hS⟩, h44.trans (wp_succ ..).symm, ?_⟩
      · show BinOp.apply .add .W64 (g 37) (UnOp.apply .not .W64 (g 57)) = _
        rw [g37, h57, add64, show UnOp.apply .not .W64 (BitVec.ofNat 64 i) = ~~~ BitVec.ofNat 64 i by simp [UnOp.apply, low, ext]]
        bv_omega
      · show g 59 = _
        rw [h59, pw_succ]; bv_omega
      · show BinOp.apply .add .W64 (g 59) (BitVec.ofNat 64 (2 ^ 64 - 8)) = _
        rw [h59, add64, pw_succ]; bv_omega
    exact .done _ ⟨_, .inl ⟨hi', stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eAJ hl.1 (rx_g R hh hi' hQ'.2.1 hQ'.2.2)
      (own_loc R.h R.hS (by have h := g42 hA; exact h)).own (fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq) hQ' trivial⟩⟩
  · have h1 : (!(SBool.cmp .eq .W64 (.var 37) (.bin .add .W64 (.var 57) (.lit 1))).eval (cA.envAt k g st.data)) = false := hcd.1
    rw [hz] at h1
    have h1 : D.tabs.length = i + 1 := by simpa using h1
    exact .done _ ⟨_, .inr (stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eAV hl.1 (by simp)
      (own_loc R.h R.hS (by have h := g42 hA; exact h)).own (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨hE, by rw [h1]; exact hS⟩ trivial)⟩

/-- **A later pattern is live, or the sums stay.** -/
theorem j_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cJ dT a e (Qj A D h q j) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cK dT a e (Qn A D h q j (j + 1)) noM g' st' ∨ At k A D nB N c m S cM dT a e (Qm A D h q j) noM g' st') st := by
  have hQ := hA.p.1.q
  obtain ⟨⟨hE, hi, h63, h59, h44, hS⟩, h45, h46⟩ := hA.p.1.q
  obtain ⟨-, hq, h54, h55, -⟩ := hE
  have hl := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [(45, 24), (46, 16)] loc cJ := ⟨rfl, rfl, rfl, rfl⟩
  have hsrc := hA.p.1.inv.src
  have live : ∀ {st' : MachineState} {T : SState}, Match (cJ.envAt k g st.data) T st'.data → st'.pc = Host.addrOf (k + cM.i) → edgeS L [(45, 24), (46, 16)] loc σJM cJ cM T = true →
      Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cK dT a e (Qn A D h q j (j + 1)) noM g' st' ∨ At k A D nB N c m S cM dT a e (Qm A D h q j) noM g' st') st' := by
    intro st' T hm hpc hok
    have hQ' : Qm A D h q j (gOf σJM (cJ.envAt k g st.data)) := 
      ⟨⟨⟨hQ.1.1, hi, h63, h59, h44, Sums.keep (env := cJ.envAt k g st.data) (by decide) hS⟩, h45, h46⟩, tabX_eval (env := cJ.envAt k g st.data) hi hsrc h46 h55⟩
    have hsrc' := src_keep (more := []) R hA hs hl.own hm hok
    refine .done _ ⟨_, .inr (stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc hok hl.1
      (rx_p R hh hi hq h45 h46 hQ'.2) (own_loc R.h R.hS (by have h := g42 hA; exact h)).own (fun p hp ↦ ?_) (fun p hp ↦ ?_) hQ' trivial)⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · show g 44 = g 45 + BitVec.ofInt 64 0
        rw [h44, h45]; exact (BitVec.add_zero _).symm
      rcases List.mem_cons.mp hp with rfl | hp
      · show g 59 = g 46 + BitVec.ofInt 64 8
        rw [h59, h46]; rfl
      · obtain rfl := List.mem_singleton.mp hp
        refine (tabX_eval (env := cM.envAt k (gOf σJM (cJ.envAt k g st.data)) st'.data) hi hsrc' h46 h55).trans ?_
        show _ = gOf σJM (cJ.envAt k g st.data) 62 + BitVec.ofInt 64 0
        rw [hQ'.2]; exact (BitVec.add_zero _).symm
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact align_ok (k := 5) (by decide) (by show (gOf σJM (cJ.envAt k g st.data) 62).toNat % _ = 0; rw [hQ'.2]; exact tab_align R hi hq)
      · obtain rfl := List.mem_singleton.mp hp
        exact tab_ok R (g := gOf σJM (cJ.envAt k g st.data)) (hA.p.1.con 18 (by decide) (by decide)) rfl
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (rx_g R hh hi h45 h46) hl.own wJ ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ live hm hpc eJM, fun st' ⟨hm, _, hpc⟩ ↦ live hm hpc eJM1, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ live hm hpc eJM2, trivial⟩
  have hz := wt_zero R hh hi (env := cJ.envAt k g st.data) hsrc h45 hcd.1 hcd.2.1 hcd.2.2.1
  exact .done _ ⟨_, .inl (stepS (Q' := Qn A D h q j (j + 1)) (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eJK hl.1 (by simp)
    (own_loc R.h R.hS (by have h := g42 hA; exact h)).own (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
    ⟨hQ.1.1, hi, h63, h59, h44, fun e he l hl ↦ (hS e he l hl).trans (by rw [pat_skip hz])⟩ trivial)⟩

/-- **A later pattern's products are added.** -/
theorem m_k (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cM dT a e (Qm A D h q j) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cK dT a e (Qn A D h q j (j + 1)) noM g' st') st := by
  obtain ⟨⟨⟨hE, hi, h63, h59, h44, hS⟩, h45, h46⟩, h62⟩ := hA.p.1.q
  obtain ⟨hB, hq, h54, h55, h56⟩ := hE
  have hl := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [(45, 24), (46, 16), (62, 192)] loc cM := ⟨rfl, rfl, rfl, rfl⟩
  have hsrc := hA.p.1.inv.src
  have kp : ∀ j < 100, gOf σMK (cM.envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv σMK j).eval _ = _
    rw [keepMK j hj]; rfl
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (rx_p R hh hi hq h45 h46 h62) hl.own wM ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : (!(SBool.cmp .ult .W64 (.var 55) (.load 14 8 8)).eval (cM.envAt k g st.data)) = true := hcd.1
    rw [ev_ult, show Sym.eval (cM.envAt k g st.data) (.var 55) = _ from h55, show Sym.eval (cM.envAt k g st.data) (.load 14 8 8) = _ from
      (pat_words (r := 14) (env := cM.envAt k g st.data) hi hsrc h46).2, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide), decide_eq_true hq] at h1
    cases h1
  · have hQ' : Qn A D h q j (j + 1) (gOf σMK (cM.envAt k g st.data)) := by
      refine ⟨?_, hi, (kp 63 (by decide)).trans h63, (kp 59 (by decide)).trans h59, (kp 44 (by decide)).trans h44, fun e he l hl ↦ ?_⟩
      · simp only [Qe, Qk, Qh, kp 50 (by decide), kp 51 (by decide), kp 52 (by decide), kp 43 (by decide), kp 53 (by decide), kp 54 (by decide), kp 55 (by decide), kp 56 (by decide)]
        exact ⟨hB, hq, h54, h55, h56⟩
      · show red ((sv σMK (100 + 6 * e + 2 * l)).eval (cM.envAt k g st.data)) ((sv σMK (100 + 6 * e + 2 * l + 1)).eval (cM.envAt k g st.data)) = _
        rw [acEq_eval _ _ _ (netM e he l hl).1, acEq_eval _ _ _ (netM e he l hl).2]
        show red (BinOp.apply .xor .W64 (g (100 + 6 * e + 2 * l + 0)) ((net l cl (tW e) gW).eval (cM.envAt k g st.data)))
          (BinOp.apply .xor .W64 (g (100 + 6 * e + 2 * l + 1)) ((net l ch (tW e) gW).eval (cM.envAt k g st.data))) = _
        rw [xor64, xor64, red_xor, prod_of R hh hi hq (env := cM.envAt k g st.data) hsrc h45 h62 he hl, pat_succ, limb_add]
        exact congrArg (· ^^^ _) (hS e he l hl)
    exact .done _ ⟨_, stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eMK hl.1 (by simp)
      (own_loc R.h R.hS ((kp 42 (by decide)).trans (g42 hA))).own (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) hQ' trivial⟩

/-- To the next pattern, or to the reduction. -/
theorem k_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cK dT a e (Qn A D h q j (j + 1)) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (j + 1 < D.tabs.length ∧ At k A D nB N c m S cJ dT a e (Qj A D h q (j + 1)) noM g' st') ∨
      At k A D nB N c m S cV dT a e (Qv A D h q) noM g' st') st := by
  obtain ⟨hE, hi, h63, h59, h44, hS⟩ := hA.p.1.q
  have hl := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [] loc cK := ⟨rfl, rfl, rfl, rfl⟩
  have hlt := len_lt R
  have e63 : BinOp.apply .sub .W64 (g 63) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (D.tabs.length - (j + 1)) := by
    rw [h63, sub64, nsub (by omega)]; congr 1
  have hz : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 63) (.lit 1)) (.lit 0)).eval (cK.envAt k g st.data) = decide (D.tabs.length = j + 1) := by
    rw [ev_eq]
    show decide (BinOp.apply .sub .W64 (g 63) (BitVec.ofNat 64 1) = BitVec.ofNat 64 0) = _
    rw [e63]
    exact decide_eq_decide.mpr ⟨fun h ↦ by have := ofNat_inj (by omega) (by decide) h; omega, fun h ↦ by rw [h, Nat.sub_self]⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hl.own wK ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : D.tabs.length = j + 1 := of_decide_eq_true (hz.symm.trans hcd.1)
    exact .done _ ⟨_, .inr (stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eKV hl.1 (by simp)
      (own_loc R.h R.hS (by have h := g42 hA; exact h)).own (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨hE, by rw [h1]; exact hS⟩ trivial)⟩
  · have h1 : ¬ D.tabs.length = j + 1 := of_decide_eq_false (hz.symm.trans hcd.1)
    have hi' : j + 1 < D.tabs.length := by omega
    have e44 : BinOp.apply .add .W64 (g 44) (BitVec.ofNat 64 24) = wp A D h (j + 1) := by rw [h44, add64, wp_succ]
    have hQ' : Qj A D h q (j + 1) (gOf σKJ (cK.envAt k g st.data)) := by
      refine ⟨⟨hE, hi', e63, ?_, ?_, Sums.keep (env := cK.envAt k g st.data) (by decide) hS⟩, e44, ?_⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 120) (g 59) = _
        rw [h59, add64, pw_succ]; bv_omega
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 44) = _
        rw [← e44, add64, add64, BitVec.add_comm]
      · show BinOp.apply .add .W64 (g 59) (BitVec.ofNat 64 112) = _
        rw [h59, add64, pw_succ]; bv_omega
    exact .done _ ⟨_, .inl ⟨hi', stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eKJ hl.1 (rx_g R hh hi' hQ'.2.1 hQ'.2.2)
      (own_loc R.h R.hS (by have h := g42 hA; exact h)).own (fun p hp ↦ by
        obtain rfl := List.mem_singleton.mp hp
        show gOf σKJ (cK.envAt k g st.data) 44 = gOf σKJ (cK.envAt k g st.data) 45 + BitVec.ofInt 64 0
        rw [show gOf σKJ (cK.envAt k g st.data) 44 = _ from hQ'.1.2.2.2.2.1, show gOf σKJ (cK.envAt k g st.data) 45 = _ from hQ'.2.1]; exact (BitVec.add_zero _).symm)
      (fun _ hq ↦ by cases hq) hQ' trivial⟩⟩

/-- **The sums are reduced.** -/
theorem v_o (R : Rn tr rt k A D nB N c m S) (hst : c.start ≤ h) (hh : h < c.stop) (hA : At k A D nB N c m S cV dT a e (Qv A D h q) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cO dT a e (Qo A D h q) noM g' st') st := by
  obtain ⟨⟨hB, hq, h54, h55, h56⟩, hS⟩ := hA.p.1.q
  have hl := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [] loc cV := ⟨rfl, rfl, rfl, rfl⟩
  have kp : ∀ j < 100, gOf σVO (cV.envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv σVO j).eval _ = _
    rw [keepVO j hj]; rfl
  have hQ' : Qo A D h q (gOf σVO (cV.envAt k g st.data)) := by
    refine ⟨?_, fun e he l hl ↦ ?_⟩
    · simp only [Qe, Qk, Qh, kp 50 (by decide), kp 51 (by decide), kp 52 (by decide), kp 43 (by decide), kp 53 (by decide), kp 54 (by decide), kp 55 (by decide), kp 56 (by decide)]
      exact ⟨hB, hq, h54, h55, h56⟩
    · have hv : e % 4 < 4 := Nat.mod_lt _ (by decide)
      have h1 := acEq_eval (env := cV.envAt k g st.data) _ _ _ (outV0 e he l hl)
      rw [outV_eval (by
        rw [show (List.range 4).map (fun j ↦ uS (e / 4 * 4 + j) l 1) = [uS (e / 4 * 4 + 0) l 1, uS (e / 4 * 4 + 1) l 1, uS (e / 4 * 4 + 2) l 1, uS (e / 4 * 4 + 3) l 1] from rfl,
          sh4_eval hv]
        congr 2
        have ee : e = e / 4 * 4 + e % 4 := by omega
        rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h <;> (rw [h] at ee ⊢; conv_rhs => rw [ee]) <;> rfl)] at h1
      have h1 : g 99 ^^^ (sv σVO (200 + 3 * e + l)).eval (cV.envAt k g st.data) = g 99 ^^^ red (g (100 + 6 * e + 2 * l + 0)) (g (100 + 6 * e + 2 * l + 1)) := h1
      rw [BitVec.xor_right_inj] at h1
      exact h1.trans (hS e he l hl)
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hl.own wV ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact .done _ ⟨_, stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eVO hl.1 (by simp)
    (own_out (g := gOf σVO (cV.envAt k g st.data)) (j := 54) (n := 8) (x := 8 * q) R hst hh ((kp 42 (by decide)).trans (g42 hA)) (by decide) (by omega) ((kp 54 (by decide)).trans h54)).2
    (fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq) hQ' trivial⟩


/-! ## The stores -/

omit [Host] in
/-- The eight elements of the job's first stage. -/
theorem new0 (D : Dat) (d : DataMem) {h q x : Nat} (hq : q < 128) (hx : x < 8) (o : Nat) :
    newAt D 0 d (1024 * h + 8 * q + x) o = (D.pat h (8 * q + x) D.tabs.length).toBytes.getD o 0 := by
  rw [newAt, show (1024 * h + 8 * q + x) / 1024 = h by omega, show (1024 * h + 8 * q + x) % 1024 = 8 * q + x by omega,
    show D.ring (1024 * h + 8 * q + x) 0 = 0 from rfl, add_zero]

/-- The end test of the eights. -/
theorem end_test {env : Env} (hE : Qe A h q env.vars) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 54) (.lit 192)) (.var 56)).eval env = decide (q + 1 = 128) := by
  obtain ⟨-, hq, h54, -, h56⟩ := hE
  rw [ev_eq]
  show decide (BinOp.apply .add .W64 (env.vars 54) (BitVec.ofNat 64 192) = env.vars 56) = _
  rw [h54, h56, add64, ent, ent, add_ofNat_add]
  refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by congr 2; omega⟩
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  omega

/-- **The store of eight elements**, from either cut before it: to the next eight, or to the rings. -/
theorem eights (R : Rn tr rt k A D nB (newAt D 0) c m S) (hst : c.start ≤ h) (hh : h < c.stop) {C : Cut2} (hs : ShapeL L [] (loc ++ [(54, 192)]) C)
    (hA : At k A D nB (newAt D 0) c m S C dT a (1024 * h + 8 * q) Q M g st) (hE : Qe A h q g) {v : Nat → Sym}
    (hv : ∀ x < 8, ∀ l < 3, (v (3 * x + l)).eval (C.envAt k g st.data) = limb (D.pat h (8 * q + x) D.tabs.length) l) {T0 T1 : SState} {σ : List (Nat × Sym)}
    (e0 : edgeS L [] (loc ++ [(54, 192)]) [] C cW T0 = true) (e1 : edgeS L [] (loc ++ [(54, 192)]) σ C cT T1 = true)
    (hσ : σ = [(54, add (.var 54) (.lit 192)), (55, add (.var 55) (.lit 1))]) (s0 : stored T0 14 192 v = true) (s1 : stored T1 14 192 v = true)
    (hr : (C.envAt k g st.data).regions[14]? = some (g 54, 192)) :
    (Match (C.envAt k g st.data) T0 st'.data → st'.pc = Host.addrOf (k + cW.i) → q + 1 = 128 →
      ∃ g', At k A D nB (newAt D 0) c m S cW dT a (1024 * h + 1024) (Qk A h) noM g' st') ∧
    (Match (C.envAt k g st.data) T1 st'.data → st'.pc = Host.addrOf (k + cT.i) → q + 1 ≠ 128 →
      ∃ g', At k A D nB (newAt D 0) c m S cT dT a (1024 * h + 8 * (q + 1)) (Qe A h (q + 1)) noM g' st') := by
  obtain ⟨hB, hq, h54, h55, h56⟩ := hE
  obtain ⟨a1, -⟩ := nums R.h hh
  obtain ⟨hw, hown⟩ := own_out (n := 8) (x := 8 * q) R hst hh (g42 hA) (by decide) (by omega) h54
  have hl := own_loc R.h R.hS (g42 hA)
  have hnew : ∀ {T : SState}, stored T 14 192 v = true → Match (C.envAt k g st.data) T st'.data → ∀ i < 192, st'.data.dmem.get? (g 54 + BitVec.ofNat 64 i) =
      some (newAt D 0 st.data.dmem (1024 * h + 8 * q + i / 24) (i % 24)) := fun hsT hm i hi ↦ by
    rw [new0 D _ hq (by omega)]
    exact elem_bytes (k := 8) (v := fun j ↦ (v j).eval (C.envAt k g st.data)) (y := fun x ↦ D.pat h (8 * q + x) D.tabs.length)
      (fun i hi ↦ stored_get hm hsT hr (Nat.le_refl _) hi) hv hi
  refine ⟨fun hm hpc hq' ↦ ?_, fun hm hpc hq' ↦ ?_⟩
  · have := stepSW (b' := 1024 * h + 8 * q + 8) (Q' := Qk A h) (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc e0 hl.1 (by omega)
      (show 1024 * h + 8 * q + 8 ≤ 1024 * nB by omega) h54 (show 192 = 24 * (1024 * h + 8 * q + 8 - (1024 * h + 8 * q)) by omega) hw.2.2 (hnew s0 hm) (by simp)
      (own_loc R.h R.hS (by have h := g42 hA; exact h)).own (fun p hp ↦ by
        obtain rfl := List.mem_singleton.mp hp
        show g 35 = g 31 + BitVec.ofInt 64 (-8)
        rw [hA.p.1.con 35 (by decide) (by decide), hA.p.1.con 31 (by decide) (by decide)]
        show A.rv = A.rv + BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8)
        bv_omega) (fun _ hq ↦ by cases hq) hB trivial
    rw [show 1024 * h + 8 * q + 8 = 1024 * h + 1024 by omega] at this
    exact ⟨_, this⟩
  · subst hσ
    have e54 : BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 192) = ent A (1024 * h + 8 * (q + 1)) := by rw [h54, add64, ent, ent, add_ofNat_add]; congr 2
    have e55 : BinOp.apply .add .W64 (g 55) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (q + 1) := by rw [h55, add64, nadd]
    have := stepSW (b' := 1024 * h + 8 * (q + 1)) (Q' := Qe A h (q + 1)) (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc e1 hl.1 (by omega)
      (show 1024 * h + 8 * (q + 1) ≤ 1024 * nB by omega) h54 (show 192 = 24 * (1024 * h + 8 * (q + 1) - (1024 * h + 8 * q)) by omega) hw.2.2 (hnew s1 hm) (by simp)
      (own_loc R.h R.hS (by have h := g42 hA; exact h)).own (al_T (D := D) (nB := nB) (m := m) fun j h1 h2 ↦ (gOf_low (N := 43) (by decide +kernel) _ h2).trans (hA.p.1.con j h1 h2))
      (fun _ hq ↦ by cases hq) ⟨hB, by omega, e54, e55, h56⟩ trivial
    exact ⟨_, this⟩

/-- **With no live pattern**, zeros are stored. -/
theorem f_end (R : Rn tr rt k A D nB (newAt D 0) c m S) (hst : c.start ≤ h) (hh : h < c.stop)
    (hA : At k A D nB (newAt D 0) c m S cF dT a (1024 * h + 8 * q) (Qi A D h q D.tabs.length) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (q + 1 = 128 ∧ At k A D nB (newAt D 0) c m S cW dT a (1024 * h + 1024) (Qk A h) noM g' st') ∨
      (q + 1 ≠ 128 ∧ At k A D nB (newAt D 0) c m S cT dT a (1024 * h + 8 * (q + 1)) (Qe A h (q + 1)) noM g' st')) st := by
  obtain ⟨hE, -, h0, h57, -⟩ := hA.p.1.q
  obtain ⟨a1, -, -, a4⟩ := nums R.h hh
  obtain ⟨hw, hown⟩ := own_out (n := 8) (x := 8 * q) R hst hh (g42 hA) (by decide) (by have := hE.2.1; omega) hE.2.2.1
  have hs : ShapeL L [] (loc ++ [(54, 192)]) cF := ⟨rfl, rfl, rfl, rfl⟩
  have g37 : g 37 = BitVec.ofNat 64 D.tabs.length := hA.p.1.con 37 (by decide) (by decide)
  have hz : (SBool.cmp .eq .W64 (.var 37) (.var 57)).eval (cF.envAt k g st.data) = true := by
    rw [ev_eq]; exact decide_eq_true (g37.trans h57.symm)
  have he := end_test (env := cF.envAt k g st.data) hE
  have E := fun st' ↦ eights (st' := st') (v := fun _ ↦ .lit 0) R hst hh hs hA hE (fun x hx l _ ↦ by rw [h0 x hx, limb_zero]; rfl) eFW eFT rfl storeF storeF1 rfl
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown wF ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ absurd (hz.symm.trans hcd.1).symm Bool.false_ne_true, trivial⟩
  · have h1 := of_decide_eq_true (he.symm.trans hcd.1)
    obtain ⟨g', h2⟩ := (E st').1 hm hpc h1
    exact .done _ ⟨g', .inl ⟨h1, h2⟩⟩
  · have h1 := of_decide_eq_false (he.symm.trans hcd.1)
    obtain ⟨g', h2⟩ := (E st').2 hm hpc h1
    exact .done _ ⟨g', .inr ⟨h1, h2⟩⟩

/-- **The reduced sums are stored.** -/
theorem o_end (R : Rn tr rt k A D nB (newAt D 0) c m S) (hst : c.start ≤ h) (hh : h < c.stop)
    (hA : At k A D nB (newAt D 0) c m S cO dT a (1024 * h + 8 * q) (Qo A D h q) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (q + 1 = 128 ∧ At k A D nB (newAt D 0) c m S cW dT a (1024 * h + 1024) (Qk A h) noM g' st') ∨
      (q + 1 ≠ 128 ∧ At k A D nB (newAt D 0) c m S cT dT a (1024 * h + 8 * (q + 1)) (Qe A h (q + 1)) noM g' st')) st := by
  obtain ⟨hE, hv⟩ := hA.p.1.q
  obtain ⟨a1, -, -, a4⟩ := nums R.h hh
  obtain ⟨hw, hown⟩ := own_out (n := 8) (x := 8 * q) R hst hh (g42 hA) (by decide) (by have := hE.2.1; omega) hE.2.2.1
  have hs : ShapeL L [] (loc ++ [(54, 192)]) cO := ⟨rfl, rfl, rfl, rfl⟩
  have he := end_test (env := cO.envAt k g st.data) hE
  have E := fun st' ↦ eights (st' := st') (v := fun j ↦ oS (j / 3) (j % 3)) R hst hh hs hA hE (fun x hx l hl ↦ by
    show g (200 + 3 * ((3 * x + l) / 3) + (3 * x + l) % 3) = _
    rw [show (3 * x + l) / 3 = x by omega, show (3 * x + l) % 3 = l by omega, hv x hx l hl]) eOW eOT rfl storeO0 storeO rfl
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown wO ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 := of_decide_eq_true (he.symm.trans hcd.1)
    obtain ⟨g', h2⟩ := (E st').1 hm hpc h1
    exact .done _ ⟨g', .inl ⟨h1, h2⟩⟩
  · have h1 := of_decide_eq_false (he.symm.trans hcd.1)
    obtain ⟨g', h2⟩ := (E st').2 hm hpc h1
    exact .done _ ⟨g', .inr ⟨h1, h2⟩⟩

/-! ## The loops -/

/-- The later patterns, from pattern `j` on. -/
theorem later (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) : ∀ (r j : Nat) (g : Nat → BitVec 64) (st : MachineState), j + r = D.tabs.length →
    At k A D nB N c m S cJ dT a e (Qj A D h q j) noM g st → Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cV dT a e (Qv A D h q) noM g' st') st
  | 0, j, g, st, hr, hA => by have := hA.p.1.q.1.2.1; omega
  | r + 1, j, g, st, hr, hA => by
    have next : ∀ {g : Nat → BitVec 64} {st : MachineState}, At k A D nB N c m S cK dT a e (Qn A D h q j (j + 1)) noM g st →
        Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cV dT a e (Qv A D h q) noM g' st') st := fun hK ↦ (k_next R hh hK).bindR fun _ ⟨_, h1⟩ ↦ by
      rcases h1 with ⟨-, h1⟩ | h1
      · exact later R hh r (j + 1) _ _ (by omega) h1
      · exact .done _ ⟨_, h1⟩
    refine (j_next R hh hA).bindR fun _ ⟨_, h1⟩ ↦ ?_
    rcases h1 with h1 | h1
    · exact next h1
    · exact (m_k R hh h1).bindR fun _ ⟨_, h2⟩ ↦ next h2

/-- **Eight elements**, from pattern `i` on while none was live. -/
theorem eight (R : Rn tr rt k A D nB (newAt D 0) c m S) (hst : c.start ≤ h) (hh : h < c.stop) : ∀ (r i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + r = D.tabs.length →
    At k A D nB (newAt D 0) c m S cF dT a (1024 * h + 8 * q) (Qi A D h q i) noM g st →
    Eventually tr (fun st' ↦ ∃ g', (q + 1 = 128 ∧ At k A D nB (newAt D 0) c m S cW dT a (1024 * h + 1024) (Qk A h) noM g' st') ∨
      (q + 1 ≠ 128 ∧ At k A D nB (newAt D 0) c m S cT dT a (1024 * h + 8 * (q + 1)) (Qe A h (q + 1)) noM g' st')) st
  | 0, i, g, st, hr, hA => by
    obtain rfl : i = D.tabs.length := by omega
    exact f_end R hst hh hA
  | r + 1, i, g, st, hr, hA => (f_g R hst hh (by omega) hA).bindR fun _ ⟨_, h1⟩ ↦ (g_next R hst hh h1).bindR fun _ ⟨_, h2⟩ ↦ by
    rcases h2 with h2 | h2
    · exact eight R hst hh r (i + 1) _ _ (by omega) h2
    · refine (p_a R hst hh h2).bindR fun _ ⟨_, h3⟩ ↦ (a_next R hh h3).bindR fun _ ⟨_, h4⟩ ↦ ?_
      have fin : ∀ {g : Nat → BitVec 64} {st : MachineState}, At k A D nB (newAt D 0) c m S cV dT a (1024 * h + 8 * q) (Qv A D h q) noM g st →
          Eventually tr (fun st' ↦ ∃ g', (q + 1 = 128 ∧ At k A D nB (newAt D 0) c m S cW dT a (1024 * h + 1024) (Qk A h) noM g' st') ∨
            (q + 1 ≠ 128 ∧ At k A D nB (newAt D 0) c m S cT dT a (1024 * h + 8 * (q + 1)) (Qe A h (q + 1)) noM g' st')) st := fun hV ↦
        (v_o R hst hh hV).bindR fun _ ⟨_, h5⟩ ↦ o_end R hst hh h5
      rcases h4 with ⟨-, h4⟩ | h4
      · exact (later R hh r (i + 1) _ _ (by omega) h4).bindR fun _ ⟨_, h5⟩ ↦ fin h5
      · exact fin h4

/-- **The patterns of a block**, from its eight elements `q` on. -/
theorem patterns (R : Rn tr rt k A D nB (newAt D 0) c m S) (hst : c.start ≤ h) (hh : h < c.stop) : ∀ (r q : Nat) (g : Nat → BitVec 64) (st : MachineState), q + r = 128 →
    At k A D nB (newAt D 0) c m S cT dT a (1024 * h + 8 * q) (Qe A h q) noM g st →
    Eventually tr (fun st' ↦ ∃ g', At k A D nB (newAt D 0) c m S cW dT a (1024 * h + 1024) (Qk A h) noM g' st') st
  | 0, q, g, st, hr, hA => by have := hA.p.1.q.2.1; omega
  | r + 1, q, g, st, hr, hA => (t_f R hst hh hA).bindR fun _ ⟨_, h1⟩ ↦ (eight R hst hh D.tabs.length 0 _ _ (Nat.zero_add _) h1).bindR fun _ ⟨_, h2⟩ ↦ by
    rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact .done _ ⟨_, h2⟩
    · exact patterns R hst hh r (q + 1) _ _ (by omega) h2

end

end ProverX64V3Clmul.Whir.BasisTerms
