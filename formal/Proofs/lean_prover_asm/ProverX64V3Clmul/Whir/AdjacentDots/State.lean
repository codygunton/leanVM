module

public import ProverX64V3Clmul.Whir.AdjacentDots.Edges
public import ProverX64V3Clmul.Whir.Slots.Kit
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
import all ProverX64V3Clmul.Whir.AdjacentDots.Edges
import all ProverX64V3Clmul.Whir.AdjacentDots.Walks

/-!
# `whir::adjacent_dots`: what its proof keeps at each cut (x86-64)

- `cx`, `good`: the function's run as a stretch of code; `regs1`, `regs2`: a cut's regions, without and with elements;
- `Base`, `P39`, `P67`, `P664`, `P688`, `P757`: the facts at the cuts, `Acc` the words of the sums; `PB`: inside a block's code, the terms of a cut's ghosts;
- `elts`: the elements that a cut names are those of the function's inputs;
- `valsC`, `v…`: the values that an edge gives to ghosts; `tail_count`: the number of pairs past the blocks.
-/

namespace ProverX64V3Clmul.Whir.AdjacentDots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr (StepSums.toNat_off)
open ProverX64V3Clmul.KeccakGkr.RowsSums
  (Sums F192sAt accW limb limbN inG Tab in_of noWrap_sub f192Byte_limb byteOf_inj noH Term den num_eq nv_lit nv_add nv_mul nv_shl nv_shr nv_ite nv_lt nv_eq nv_and)
open ProverX64V3Clmul.Whir.Slots (Cx Good Obj WObj regsC Regs Keep lookN)

set_option Elab.async false

@[expose] public section

/-- The function's run, entered at `m`, as a stretch of code. -/
def cx [Kraken.Labels] (A : DotsAt) (m : MachineData) : Cx := ⟨m, 920, 920, A.R, InRange A.out 96⟩

/-- At a cut, for some ghosts. -/
def AtD [Host] (k : Nat) (x : Cx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k x.m0 920 x.Out noH B P g st

/-- The ghosts from `b` on are the words of `s`. -/
def Acc (g : Nat → BitVec 64) (b : Nat) (s : Sums) : Prop := ∀ i < 12, g (b + i) = accW s i

/-- At every cut: the memory but the stack and the place of the sums is the entry's, and the constant's region is found. -/
structure Base [Kraken.Labels] (A : DotsAt) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cx A m) d
  g18 : g 18 = addrOf dotsOne

/-- And, until the blocks are done, the number of blocks. -/
structure Base2 [Kraken.Labels] (A : DotsAt) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base A m g d where
  g44 : g 44 = BitVec.ofNat 64 (A.n / 16)
  g45 : g 45 = BitVec.ofNat 64 (A.n / 16)

/-- At the start of block `j`. -/
structure P39 [Kraken.Labels] (A : DotsAt) (F G : ℕ → F192) (m : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base2 A m g d where
  hj : j < A.n / 16
  g46 : g 46 = BitVec.ofNat 64 (A.n / 16)
  g208 : g 208 = BitVec.ofNat 64 j
  acc : Acc g 196 (dots F G (8 * j))

/-- And its elements' regions are found. -/
structure P67 [Kraken.Labels] (A : DotsAt) (F G : ℕ → F192) (m : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends P39 A F G m j g d where
  g209 : g 209 = BitVec.ofNat 64 (384 * j)
  g210 : g 210 = A.fp + BitVec.ofNat 64 (384 * j)
  g211 : g 211 = A.bp + BitVec.ofNat 64 (384 * j)

/-- **Inside a block's code** that started with the ghosts `g0`: the ghosts below `220` are as then, the others have the terms of the table `e`. -/
structure PB [Kraken.Labels] (A : DotsAt) (m : MachineData) (g0 : Nat → BitVec 64) (e : Tab) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cx A m) d
  low : ∀ j < 220, g j = g0 j
  tab : ∀ j l, lookN 108 e j = some l → g j = den (limbN (inG g0)) l

/-- Past the blocks. -/
structure P664 [Kraken.Labels] (A : DotsAt) (F G : ℕ → F192) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base2 A m g d where
  acc : Acc g 196 (dots F G (8 * (A.n / 16)))

/-- Before pair `p` of the pairs past the blocks, its elements' regions found. -/
structure P688 [Kraken.Labels] (A : DotsAt) (F G : ℕ → F192) (m : MachineData) (p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base A m g d where
  hp : p < A.n / 2 % 8
  g47 : g 47 = A.fp + BitVec.ofNat 64 (384 * (A.n / 16) + 40)
  g48 : g 48 = A.bp + BitVec.ofNat 64 (384 * (A.n / 16) + 40)
  g49 : g 49 = BitVec.ofNat 64 (48 * (A.n / 2 % 8))
  g209 : g 209 = BitVec.ofNat 64 (48 * p)
  g210 : g 210 = A.fp + BitVec.ofNat 64 (384 * (A.n / 16) + 48 * p)
  g211 : g 211 = A.bp + BitVec.ofNat 64 (384 * (A.n / 16) + 48 * p)
  acc : Acc g 196 (dots F G (8 * (A.n / 16)))
  tail : Acc g 184 (dots (fun i ↦ F (2 * (8 * (A.n / 16)) + i)) (fun i ↦ G (2 * (8 * (A.n / 16)) + i)) p)

/-- All done. -/
structure P757 [Kraken.Labels] (A : DotsAt) (F G : ℕ → F192) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base A m g d where
  acc : Acc g 196 (dots F G (A.n / 2))

/-! ## The values of an edge's ghosts -/

/-- The ghosts of `l` get these values. -/
def valsC (σ : List (Nat × Sym)) (l : List (Nat × Sym)) : Bool := l.all fun p ↦ decide (sv σ p.1 = p.2)

/-- So do the twelve from `b` on. -/
def accC (σ : List (Nat × Sym)) (b : Nat) (f : Nat → Sym) : Bool := (List.range 12).all fun i ↦ decide (sv σ (b + i) = f i)

/-- The ghosts that an edge keeps. -/
def same (l : List Nat) : List (Nat × Sym) := l.map fun j ↦ (j, .var j)

def shr4 (j : Nat) : Sym := .bin .shr .W64 (.var j) (.lit 4)
def mns (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b
/-- Block `208`'s offset. -/
def off39 : Sym := .bin .add .W64 (.bin .shl .W64 (.var 208) (.lit 7)) (.bin .mul .W64 (.bin .shl .W64 (.var 208) (.lit 7)) (.lit 2))
/-- The blocks' bytes, by the ghost that holds their number. -/
def past (j : Nat) : Sym := .bin .shl .W64 (.bin .add .W64 (.var j) (.bin .mul .W64 (.var j) (.lit 2))) (.lit 7)
def fst47 : Sym := ad (.lit 40) (ad (.var 4) (past 45))
def fst48 : Sym := ad (.lit 40) (ad (past 44) (.var 2))
/-- The pairs past the blocks, by the ghost that holds the length. -/
def cnt (j : Nat) : Sym := .bin .and .W32 (.bin .shr .W32 (.var j) (.lit 1)) (.lit 7)
def cnt16 : Sym := .bin .shl .W32 (mns (cnt 8) (cnt 3)) (.lit 4)
/-- Nothing to do. -/
def isZero (a : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)

end

public section

theorem vE_39 : (valsC gE_39 [(18, .var 18), (44, shr4 8), (45, shr4 3), (46, mns (shr4 8) (shr4 3)), (208, .lit 0)] && accC gE_39 196 fun _ ↦ .lit 0) = true := by
  decide +kernel
theorem vE_664 : (valsC gE_664 [(18, .var 18), (44, shr4 8), (45, shr4 3)] && accC gE_664 196 fun _ ↦ .lit 0) = true := by decide +kernel
theorem v39 : (valsC g39 ((209, off39) :: (210, ad (.var 4) off39) :: (211, ad (.var 2) off39) :: same [18, 44, 45, 46, 208]) && accC g39 196 fun i ↦ .var (196 + i)) = true := by
  decide +kernel
theorem v628_39 : (valsC g628_39 ((208, ad (.var 208) (.lit 1)) :: same [18, 44, 45, 46]) && accC g628_39 196 fun i ↦ .var (gaEnd i)) = true := by decide +kernel
theorem v628_664 : (valsC g628_664 (same [18, 44, 45]) && accC g628_664 196 fun i ↦ .var (gaEnd i)) = true := by decide +kernel
theorem v664_757 : (valsC g664_757 (same [18]) && accC g664_757 196 fun i ↦ .var (196 + i)) = true := by decide +kernel
theorem v664_688 : (valsC g664_688 [(18, .var 18), (47, fst47), (48, fst48), (49, .bin .add .W64 cnt16 (.bin .mul .W64 cnt16 (.lit 2))), (209, .lit 0),
    (210, ad fst47 (.lit (2 ^ 64 - 40))), (211, ad fst48 (.lit (2 ^ 64 - 40)))] && accC g664_688 196 (fun i ↦ .var (196 + i)) && accC g664_688 184 fun _ ↦ .lit 0) = true := by
  decide +kernel
theorem v688_688 : (valsC g688_688 ((209, ad (.lit 48) (.var 209)) :: (210, ad (.var 210) (.lit 48)) :: (211, ad (.var 211) (.lit 48)) :: same [18, 47, 48, 49]) &&
    accC g688_688 196 fun i ↦ .var (196 + i)) = true := by decide +kernel
theorem v688_757 : valsC g688_757 (same [18]) = true := by decide +kernel

section
variable [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env}

theorem valsC_get {l : List (Nat × Sym)} (h : valsC σ l = true) {j : Nat} {s : Sym} (hm : (j, s) ∈ l) : gOf σ env j = s.eval env := by
  have := of_decide_eq_true (List.all_eq_true.mp h _ hm)
  unfold gOf
  rw [show sv σ j = s from this]

/-- A ghost that the edge keeps. -/
theorem valsC_same {l : List (Nat × Sym)} (h : valsC σ l = true) {j : Nat} (hm : (j, Sym.var j) ∈ l) : gOf σ env j = env.vars j := valsC_get h hm

theorem accC_get {b : Nat} {f : Nat → Sym} (h : accC σ b f = true) {i : Nat} (hi : i < 12) : gOf σ env (b + i) = (f i).eval env := by
  have := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  unfold gOf
  rw [this]

theorem isZero_ev {a : Sym} {v : Nat} (ha : a.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) : (isZero a).eval env = decide (v = 0) := by
  refine nv_eq (x := v) (y := 0) ?_ (nv_lit 0) hv (by decide)
  show BinOp.apply .and .W64 (a.eval env) (a.eval env) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, ha]

theorem mns_ev {a b : Sym} {v : Nat} (ha : a.eval env = BitVec.ofNat 64 v) (hb : b.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (mns a b).eval env = BitVec.ofNat 64 v := (nv_ite (nv_lt ha hb hv hv) ha hb).trans (num_eq (ite_self _))

theorem nv_shr32 {a : Sym} {x : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) : (Sym.bin .shr .W32 a (.lit 1)).eval env = BitVec.ofNat 64 (x % 2 ^ 32 / 2) := by
  show BinOp.apply .shr .W32 (a.eval env) (BitVec.ofNat 64 1) = _
  simp only [BinOp.apply, low, ext, Width.bits, shiftCount_lit .W32 1 (by decide), ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem nv_shl32 {a : Sym} {x : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hx : x < 8) : (Sym.bin .shl .W32 a (.lit 4)).eval env = BitVec.ofNat 64 (x * 16) := by
  show BinOp.apply .shl .W32 (a.eval env) (BitVec.ofNat 64 4) = _
  simp only [BinOp.apply, low, ext, Width.bits, shiftCount_lit .W32 4 (by decide), ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The pairs past the blocks.** -/
theorem tail_count {j n : Nat} (hg : env.vars j = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : (cnt j).eval env = BitVec.ofNat 64 (n / 2 % 8) := by
  refine (nv_and (w := .W32) (m := 7) (nv_shr32 (a := .var j) hg hn) (by decide) (by decide)).trans (num_eq ?_)
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

/-! ## The elements -/

/-- The named limbs are the ghosts from `100` on. -/
theorem limbN_g (g : Nat → BitVec 64) (i : Nat) : limbN (inG g) i = g (100 + i) := by
  unfold limbN limb inG
  split
  · exact congrArg g (by omega)
  · split <;> exact congrArg g (by omega)

theorem den1 (b : Nat → BitVec 64) (i : Nat) : den b [(0, .v i)] = b i := by simp [den, ProverX64V3Clmul.KeccakGkr.RowsSums.opV, ProverX64V3Clmul.KeccakGkr.RowsSums.Atom.val]

theorem look_nil {g : Nat → BitVec 64} : ∀ j l, lookN 108 [] j = some l → g j = den (limbN (inG g)) l := fun j l hj ↦ by
  unfold lookN at hj
  split at hj
  · cases hj
    rw [den1, limbN_g]
    exact congrArg g (by omega)
  · cases hj

section
variable [Kraken.Labels] {A : DotsAt} {F G : ℕ → F192} {m : MachineData}

omit [Kraken.Labels] in
/-- **The elements named from the ghost `100 + 3 * v` on**, at the region with the base `b`. -/
theorem elts {a b : BitVec 64} {f : ℕ → F192} (hf : F192sAt m.dmem a A.n f) {g : Nat → BitVec 64} {d : MachineData} (hd : ∀ i < 24 * A.n, d.dmem.get? (a + BitVec.ofNat 64 i) =
    m.dmem.get? (a + BitVec.ofNat 64 i)) {s c v : Nat} (hb : b = a + BitVec.ofNat 64 (24 * s)) (hs : s + c ≤ A.n)
    (hw : ∀ j < 3 * c, ∀ i < 8, d.dmem.get? (b + BitVec.ofNat 64 (8 * j + i)) = some (Sym.byteOf (g (100 + (3 * v + j))) i)) : ∀ q < c, inG g (v + q) = f (s + q) := fun q hq ↦ by
  have e : ∀ k < 3, g (100 + (3 * v + (3 * q + k))) = limb (f (s + q)) k := fun k hk ↦ byteOf_inj fun i hi ↦ by
    have h1 := hw (3 * q + k) (by omega) i hi
    rw [hb, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * s + (8 * (3 * q + k) + i) = 24 * (s + q) + (8 * k + i) by omega, hd _ (by omega),
      hf (s + q) (by omega) _ (by omega), f192Byte_limb _ hk hi] at h1
    exact (Option.some.inj h1).symm
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
  unfold inG
  rw [show 100 + 3 * (v + q) = 100 + (3 * v + (3 * q + 0)) by omega, show 101 + 3 * (v + q) = 100 + (3 * v + (3 * q + 1)) by omega,
    show 102 + 3 * (v + q) = 100 + (3 * v + (3 * q + 2)) by omega, e0, e1, e2]
  rfl

theorem DotsPre.lt (h : DotsPre A F G m) : 24 * A.n ≤ 2 ^ 64 := by
  have := h.fEnd
  unfold NoWrap at this
  omega

omit [Kraken.Labels] in
theorem mapped_of {a : BitVec 64} {f : ℕ → F192} (hf : F192sAt m.dmem a A.n f) {q : BitVec 64} (hq : InRange a (24 * A.n) q) : (m.dmem.get? q).isSome := by
  have h1 : (q - a).toNat < 24 * A.n := hq
  have := hf ((q - a).toNat / 24) (by omega) ((q - a).toNat % 24) (by omega)
  rw [Nat.div_add_mod, BarFix.at_off] at this
  rw [this]; rfl

/-- **The run is a stretch of code.** -/
theorem good (h : DotsPre A F G m) : Good (cx A m) where
  stk := h.stack
  al := h.rule.align
  room := Nat.le_refl _
  df := h.rule.df
  reads q hq := ⟨hq.elim (mapped_of h.f) fun hq ↦ hq.elim (mapped_of h.b) fun hq ↦ BarFix.mapped h.one.1.1 hq, h.readApart q hq, fun ho ↦ (h.outApart q ho).1 hq⟩
  owns q hq := ⟨BarFix.mapped h.out.1 hq, (h.outApart q hq).2⟩

theorem objR {a : BitVec 64} (hw : NoWrap a (24 * A.n)) (hR : ∀ q, InRange a (24 * A.n) q → A.R q) {o sz : Nat} (hs : o + sz ≤ 24 * A.n) (h0 : 0 < sz) :
    Obj (cx A m) (a + BitVec.ofNat 64 o) sz :=
  ⟨(noWrap_sub hw hs h0).1, h0, fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hR _ (in_of hw (by omega))⟩

theorem objOne (h : DotsPre A F G m) {g : Nat → BitVec 64} (h18 : g 18 = addrOf dotsOne) : Obj (cx A m) (g 18) 8 := by
  rw [h18]
  exact ⟨h.one.2, by decide, fun i hi ↦ .inr (.inr (in_of h.one.2 hi))⟩

theorem objOut (h : DotsPre A F G m) {g : Nat → BitVec 64} (hf : Fixed m 920 g) : WObj (cx A m) (g 5) 96 := by
  rw [show g 5 = A.out from (hf.regs .rdi).trans h.rdi]
  exact ⟨h.out.2, by decide, fun i hi ↦ in_of h.out.2 hi⟩

/-- A cut's regions. -/
theorem regs1 (h : DotsPre A F G m) {g : Nat → BitVec 64} (hf : Fixed m 920 g) (h18 : g 18 = addrOf dotsOne) {B : Cut2} (hB : regsC 920 B [(18, 8)] [(5, 96)] = true) :
    Regs (cx A m) B g := by
  refine Regs.of (x := cx A m) hB (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦ ?_
  · rw [List.mem_singleton.mp hp]; exact objOne h h18
  · rw [List.mem_singleton.mp hp]; exact objOut h hf
  · exact absurd ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hp').symm) hne

/-- And with elements of `f` and of `b`. -/
theorem regs2 (h : DotsPre A F G m) {g : Nat → BitVec 64} (hf : Fixed m 920 g) (h18 : g 18 = addrOf dotsOne) {o sz : Nat} (hs : o + sz ≤ 24 * A.n) (h0 : 0 < sz)
    (h210 : g 210 = A.fp + BitVec.ofNat 64 o) (h211 : g 211 = A.bp + BitVec.ofNat 64 o) {B : Cut2} (hB : regsC 920 B [(18, 8), (210, sz), (211, sz)] [(5, 96)] = true) :
    Regs (cx A m) B g := by
  refine Regs.of (x := cx A m) hB (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact objOne h h18
    · show Obj _ (g 210) sz
      rw [h210]; exact objR h.fEnd (fun _ ↦ .inl) hs h0
    · show Obj _ (g 211) sz
      rw [h211]; exact objR h.bEnd (fun _ h ↦ .inr (.inl h)) hs h0
  · rw [List.mem_singleton.mp hp]; exact objOut h hf
  · exact absurd ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hp').symm) hne

/-- The inputs at a cut. -/
theorem keepF (h : DotsPre A F G m) {d : MachineData} (hK : Keep (cx A m) d) : ∀ i < 24 * A.n, d.dmem.get? (A.fp + BitVec.ofNat 64 i) = m.dmem.get? (A.fp + BitVec.ofNat 64 i) :=
  fun _ hi ↦ hK.read (good h) (.inl (in_of h.fEnd hi))

theorem keepG (h : DotsPre A F G m) {d : MachineData} (hK : Keep (cx A m) d) : ∀ i < 24 * A.n, d.dmem.get? (A.bp + BitVec.ofNat 64 i) = m.dmem.get? (A.bp + BitVec.ofNat 64 i) :=
  fun _ hi ↦ hK.read (good h) (.inr (.inl (in_of h.bEnd hi)))

end

end

end ProverX64V3Clmul.Whir.AdjacentDots
