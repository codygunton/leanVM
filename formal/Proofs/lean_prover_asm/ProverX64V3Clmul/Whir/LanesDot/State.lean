module

public import ProverX64V3Clmul.Whir.LanesDot.Edges
public import ProverX64V3Clmul.Whir.AdjacentDots.State
import all ProverX64V3Clmul.Whir.LanesDot.Edges

/-!
# `whir_lanes::dot`: what its proof keeps at each cut (x86-64)

`cx`, `good`: the function's run as a stretch of code. `regs1`, `regs2`: a cut's regions, without and with elements. `P23`, `PB`, `P167`, `PT`, `P404`: the facts at the
cuts. `cnt_ev`, `past_ev`: the number of elements past the blocks, the blocks' bytes. `named`: the elements that a cut names are those of the function's inputs.
-/

namespace ProverX64V3Clmul.Whir.LanesDot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.RowsSums
  (F192sAt limb limbN inG Tab in_of noWrap_sub noH Term den num_eq nv_lit nv_add nv_mul nv_shl nv_shr nv_ite nv_lt nv_eq)
open ProverX64V3Clmul.Whir.Slots (Cx Good Obj WObj regsC limC Regs Keep lookN)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll learn learnOk)

set_option Elab.async false

@[expose] public section

/-- The function's run, entered at `m`, as a stretch of code. -/
def cx (A : DotAt) (m : MachineData) : Cx := ⟨m, 104, 104, A.R, InRange A.out 48⟩

/-- At a cut, for some ghosts. -/
def AtD [Host] (k : Nat) (x : Cx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k x.m0 104 x.Out noH B P g st

/-- At the start of block `j`, its elements' regions found. -/
structure P23 (A : DotAt) (F G : ℕ → F192) (m : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cx A m) d
  hj : j < A.n / 8
  g44 : g 44 = BitVec.ofNat 64 (A.n % 8)
  g45 : g 45 = BitVec.ofNat 64 (A.n % 8)
  g46 : g 46 = BitVec.ofNat 64 (192 * (A.n / 8))
  g47 : g 47 = A.pp + BitVec.ofNat 64 160
  g48 : g 48 = A.ap + BitVec.ofNat 64 160
  g60 : g 60 = BitVec.ofNat 64 (192 * j)
  g61 : g 61 = A.ap + BitVec.ofNat 64 (192 * j)
  g62 : g 62 = A.pp + BitVec.ofNat 64 (192 * j)
  acc : Acc6 g 148 (dotU F G (8 * j))

/-- **Inside a block's code** that started with the ghosts `g0`: the ghosts below `154` are as then, the others have the terms of the table `e`. -/
structure PB (A : DotAt) (m : MachineData) (g0 : Nat → BitVec 64) (e : Tab) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cx A m) d
  low : ∀ j < 154, g j = g0 j
  tab : ∀ j l, lookN 54 e j = some l → g j = den (limbN (inG g0)) l

/-- Past the blocks, some elements left. -/
structure P167 (A : DotAt) (F G : ℕ → F192) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cx A m) d
  pos : 0 < A.n % 8
  g51 : g 51 = BitVec.ofNat 64 (A.n % 8)
  acc : Acc6 g 148 (dotU F G (8 * (A.n / 8)))

/-- Before element `q` of these, its regions found. -/
structure PT (A : DotAt) (F G : ℕ → F192) (m : MachineData) (q : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cx A m) d
  hq : q < A.n % 8
  g49 : g 49 = A.ap + BitVec.ofNat 64 (192 * (A.n / 8))
  g50 : g 50 = A.pp + BitVec.ofNat 64 (192 * (A.n / 8))
  g51 : g 51 = BitVec.ofNat 64 (A.n % 8)
  g61 : g 61 = A.ap + BitVec.ofNat 64 (192 * (A.n / 8) + 24 * q)
  g62 : g 62 = A.pp + BitVec.ofNat 64 (192 * (A.n / 8) + 24 * q)
  acc : Acc6 g 148 (dotU F G (8 * (A.n / 8) + q))

/-- All done. -/
structure P404 (A : DotAt) (F G : ℕ → F192) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cx A m) d
  acc : Acc6 g 148 (dotU F G A.n)

end

public section

/-! ## Numbers -/

section
variable [Kraken.Labels] {env : Env}

/-- **The number of elements past the blocks.** -/
theorem cnt_ev {j n : Nat} (hg : env.vars j = BitVec.ofNat 64 n) : (cnt j).eval env = BitVec.ofNat 64 (n % 8) := by
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars j)) (BitVec.ofNat 64 7) = _
  rw [hg]
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 32 7).toNat = 2 ^ 3 - 1 := rfl
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_ofNat_of_le (show 32 ≤ 64 by decide), BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 7 % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem mn_ev {a b : Sym} {v : Nat} (ha : a.eval env = BitVec.ofNat 64 v) (hb : b.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (mn a b).eval env = BitVec.ofNat 64 v := (nv_ite (nv_lt ha hb hv hv) ha hb).trans (num_eq (ite_self _))

/-- **The blocks' bytes.** -/
theorem past_ev {j n : Nat} (hg : env.vars j = BitVec.ofNat 64 n) (hn : 24 * n < 2 ^ 63) : (pastB j).eval env = BitVec.ofNat 64 (192 * (n / 8)) := by
  have hm : (Sym.bin .and .W64 (.var j) (.lit 576460752303423480)).eval env = BitVec.ofNat 64 (8 * (n / 8)) := by
    show BinOp.apply .and .W64 (env.vars j) (BitVec.ofNat 64 576460752303423480) = _
    rw [hg]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * (n / 8) < 2 ^ 64 by omega)]
    apply Nat.eq_of_testBit_eq
    intro i
    have e : 576460752303423480 % 2 ^ 64 = (2 ^ 56 - 1) * 2 ^ 3 := by decide
    rw [e, show 8 * (n / 8) = n / 2 ^ 3 * 2 ^ 3 by omega, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    by_cases hi : 3 ≤ i
    · rw [show i - 3 + 3 = i by omega]
      by_cases h59 : i < 59
      · simp [hi, show i - 3 < 56 by omega]
      · have : n < 2 ^ i := Nat.lt_of_lt_of_le (show n < 2 ^ 59 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow this]
    · simp [hi]
  exact (nv_mul (nv_add hm (nv_mul hm 2)) 8).trans (num_eq (by omega))

/-- The test of the number of elements. -/
theorem eq32 {j c v : Nat} (hg : env.vars j = BitVec.ofNat 64 c) (hc : c < 8) (hv : v < 8) : (SBool.cmp .eq .W32 (.var j) (.lit v)).eval env = decide (c = v) := by
  show CmpOp.apply .eq .W32 (env.vars j) (BitVec.ofNat 64 v) = _
  rw [hg]
  interval_cases c <;> interval_cases v <;> rfl

end

/-! ## The regions -/

section
variable {A : DotAt} {F G : ℕ → F192} {m : MachineData}

/-- **The run is a stretch of code.** -/
theorem good (h : DotPre A F G m) : Good (cx A m) where
  stk := h.stack
  al := h.rule.1
  room := Nat.le_refl _
  df := h.rule.2
  reads q hq := ⟨hq.elim (AdjacentDots.mapped_of (A := ⟨0, 0, A.n, 0⟩) h.a) (AdjacentDots.mapped_of (A := ⟨0, 0, A.n, 0⟩) h.p), h.readApart q hq, fun ho ↦ (h.outApart q ho).1 hq⟩
  owns q hq := ⟨BarFix.mapped h.out.1 hq, (h.outApart q hq).2⟩

theorem objR {a : BitVec 64} (hw : NoWrap a (24 * A.n)) (hR : ∀ q, InRange a (24 * A.n) q → A.R q) {o sz : Nat} (hs : o + sz ≤ 24 * A.n) (h0 : 0 < sz) :
    Obj (cx A m) (a + BitVec.ofNat 64 o) sz :=
  ⟨(noWrap_sub hw hs h0).1, h0, fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hR _ (in_of hw (by omega))⟩

theorem objOut (h : DotPre A F G m) {g : Nat → BitVec 64} (hf : Fixed m 104 g) : WObj (cx A m) (g 5) 48 := by
  rw [show g 5 = A.out from (hf.regs .rdi).trans h.rdi]
  exact ⟨h.out.2, by decide, fun i hi ↦ in_of h.out.2 hi⟩

/-- A cut's regions. -/
theorem regs1 (h : DotPre A F G m) {g : Nat → BitVec 64} (hf : Fixed m 104 g) {B : Cut2} (hB : regsC 104 B [] [(5, 48)] = true) : Regs (cx A m) B g := by
  refine Regs.of (x := cx A m) hB (fun p hp ↦ by cases hp) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦ ?_
  · rw [List.mem_singleton.mp hp]; exact objOut h hf
  · exact absurd ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hp').symm) hne

/-- And with elements of `a` and of `p`. -/
theorem regs2 (h : DotPre A F G m) {g : Nat → BitVec 64} (hf : Fixed m 104 g) {o sz : Nat} (hs : o + sz ≤ 24 * A.n) (h0 : 0 < sz)
    (h61 : g 61 = A.ap + BitVec.ofNat 64 o) (h62 : g 62 = A.pp + BitVec.ofNat 64 o) {B : Cut2} (hB : regsC 104 B [(61, sz), (62, sz)] [(5, 48)] = true) :
    Regs (cx A m) B g := by
  refine Regs.of (x := cx A m) hB (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show Obj _ (g 61) sz
      rw [h61]; exact objR h.aEnd (fun _ ↦ .inl) hs h0
    · show Obj _ (g 62) sz
      rw [h62]; exact objR h.pEnd (fun _ ↦ .inr) hs h0
  · rw [List.mem_singleton.mp hp]; exact objOut h hf
  · exact absurd ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hp').symm) hne

/-- **The elements that a cut names**: `c` of `a` from the name `0`, `c` of `p` from the name `c`, from the element `s` on. `P` is a fact that does not hang on these names. -/
theorem named [Host] (h : DotPre A F G m) {k c s : Nat} {A' : Cut2} (hck : eltC c A' ((eltW c).foldl learn A') = true)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState} (hA : AtD k (cx A m) A' P st) (hs : s + c ≤ A.n)
    (hP : ∀ {g d}, P g d → Keep (cx A m) d ∧ g 61 = A.ap + BitVec.ofNat 64 (24 * s) ∧ g 62 = A.pp + BitVec.ofNat 64 (24 * s))
    (hn : ∀ {g g' d}, P g d → (∀ j, ¬ (100 ≤ j ∧ j < 100 + 6 * c) → g' j = g j) → P g' d) :
    ∃ g, At2 k m 104 (cx A m).Out noH ((eltW c).foldl learn A') P g st ∧ (∀ q < c, inG g q = F (s + q)) ∧ ∀ q < c, inG g (c + q) = G (s + q) := by
  simp only [eltC, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨h1, r2⟩, r3⟩, -⟩, -⟩, h4⟩ := hck
  obtain ⟨g, hA⟩ := hA
  have hb : ∀ w ∈ eltW c, 100 ≤ w.2.2 ∧ w.2.2 < 100 + 6 * c := fun w hw ↦ by
    simp only [eltW, List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> dsimp only <;> omega
  obtain ⟨g', hA2, -⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) (eltW c) hA h1 fun g' hg' ↦
    hn hA.p fun j hj ↦ hg' j fun w hw e ↦ hj (by rw [e]; exact hb w hw)
  have hA2 : At2 k m 104 (cx A m).Out noH ((eltW c).foldl learn A') P g' st := hA2
  obtain ⟨hK, g1, g2⟩ := hP hA2.p
  have hw := fun i (hi : i < 3 * c) ↦ Bool.and_eq_true_iff.mp (List.all_eq_true.mp h4 i (List.mem_range.mpr hi))
  have bs : ∀ {r v n : Nat}, ((eltW c).foldl learn A').rs[r]? = some (v, n) → (((eltW c).foldl learn A').envAt k g' st.data).base r = g' v := fun {r v n} e ↦ by
    have := Cut.regions_get ((eltW c).foldl learn A').toCut g' r
    rw [e] at this
    show (((((eltW c).foldl learn A').toCut.regions g')[r]?).map (·.1)).getD 0 = _
    rw [this]; rfl
  have b2 := bs (of_decide_eq_true r2)
  have b3 := bs (of_decide_eq_true r3)
  refine ⟨g', hA2, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have := AdjacentDots.elts (A := ⟨0, 0, A.n, 0⟩) h.a (fun i hi ↦ hK.read (good h) (.inl (in_of h.aEnd hi))) (g := g') (s := s) (c := c) (v := 0) g1 hs
      (fun i hi o ho ↦ by rw [← b2]; exact hA2.m.known _ (of_decide_eq_true (hw i hi).1) o ho) q hq
    rwa [Nat.zero_add] at this
  · exact AdjacentDots.elts (A := ⟨0, 0, A.n, 0⟩) h.p (fun i hi ↦ hK.read (good h) (.inr (in_of h.pEnd hi))) (g := g') (s := s) (c := c) (v := c) g2 hs
      (fun i hi o ho ↦ by rw [← b3]; exact hA2.m.known _ (of_decide_eq_true (hw i hi).2) o ho) q hq

end

end

end ProverX64V3Clmul.Whir.LanesDot
