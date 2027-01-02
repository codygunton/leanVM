module

public import ProverX64V3Clmul.Whir.FoldMsg.Stage.Checks
public import ProverX64V3Clmul.Whir.FoldMsg.Stage.Contract
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Norm

/-!
# `fold_and_msg_lsb`'s inner closure: what its proof keeps at each cut (x86-64)

- `cx`, `good`: the run as a stretch of code; `gA` its ghosts, `in_words` the words that it finds; `regs1`, `regs2` a cut's regions;
- `Made A F G r h n d`: in the half `h`, `n` elements are folded, and in the second half all of the first array; `Made.ext`: more elements;
- `Pc`, `Pv`, `Pp`, `Po`, `Ps`, `Pm`: the facts at the cuts; `loads_of`, `prods_of`, `folds_of`: the values that they name.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Stage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots (dotsOne)
open ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Whir.ChunkWalk (xor64 clmul64 clmulhi64 load_word wordAt_of_bytes limb_add)
open ProverX64V3Clmul.KeccakGkr.RowsSums (F192sAt f192Byte limb f192Byte_limb in_of noWrap_sub noH)
open ProverAsm.Field.Lanes (red tab0 tab1)

set_option Elab.async false

@[expose] public section

variable [Kraken.Labels]

/-- The run entered at `m` as a stretch of code. -/
def cx (A : StageAt) (m : MachineData) : Cx := ⟨m, 920, 824, A.R m, A.O⟩

/-- The run's objects by their ghosts. -/
def cst (A : StageAt) (r : F192) (m : MachineData) : List (Nat × BitVec 64) :=
  [(18, rspOf m + 8#64), (19, A.rp), (20, addrOf tab4L), (21, addrOf tab2L), (30, A.fp), (31, A.bp), (32, BitVec.ofNat 64 A.N), (33, BitVec.ofNat 64 A.s),
    (34, BitVec.ofNat 64 (A.s + 2 * A.k)), (35, r.c0), (36, r.c1), (37, r.c2)]

/-- **The run's ghosts.** -/
def gA (A : StageAt) (r : F192) (m : MachineData) (j : Nat) : BitVec 64 := if j < 18 then fixedG m 824 j else ((cst A r m).lookup j).getD 0

/-- A half's input, its elements, and its output. -/
def xB (A : StageAt) (h : Bool) : BitVec 64 := if h then A.bp else A.fp
def XF (F G : ℕ → F192) (h : Bool) : ℕ → F192 := if h then G else F
def oB (A : StageAt) (h : Bool) : BitVec 64 := if h then A.bo else A.fo

/-- **In the half `h`, `n` elements are folded.** -/
def Made (A : StageAt) (F G : ℕ → F192) (r : F192) (h : Bool) (n : Nat) (d : DataMem) : Prop :=
  F192sAt d A.fo (if h then A.k else n) (foldF F r A.s) ∧ F192sAt d A.bo (if h then n else 0) (foldF G r A.s)

/-- At every cut of the half `h`, `n` elements folded. -/
structure Pc (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (h : Bool) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cx A m) d
  low : ∀ j < 55, g j = gA A r m j
  made : Made A F G r h n d.dmem

/-- The places of block `b`. -/
structure At8 (A : StageAt) (h : Bool) (b : Nat) (g : Nat → BitVec 64) : Prop where
  hb : b < A.k / 8
  g55 : g 55 = BitVec.ofNat 64 (192 * b)
  g56 : g 56 = xB A h + BitVec.ofNat 64 (24 * (A.s + 16 * b))
  g57 : g 57 = oB A h + BitVec.ofNat 64 (24 * (8 * b))
  g59 : g 59 = BitVec.ofNat 64 (192 * (A.k / 8))

/-- **At block `b`.** -/
structure Pv (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (h : Bool) (b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pc A F G r m h (8 * b) g d where
  at8 : At8 A h b g

/-- The limbs of the first inputs of `c` pairs from pair `p` on, and their products' coefficients, whose reductions are the products with `r`. -/
structure Prods (A : StageAt) (F G : ℕ → F192) (r : F192) (h : Bool) (p c : Nat) (g : Nat → BitVec 64) : Prop where
  first : ∀ e < c, ∀ l < 3, g (100 + 3 * (2 * e) + l) = limb (XF F G h (A.s + 2 * (p + e))) l
  prod : ∀ e < c, ∀ l < 3, red (g (150 + 6 * e + 2 * l)) (g (150 + 6 * e + 2 * l + 1)) =
    ChunkWalk.limb (r.toE * ((XF F G h (A.s + 2 * (p + e))).toE + (XF F G h (A.s + 2 * (p + e) + 1)).toE)) l

/-- And its products. -/
structure Pp (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (h : Bool) (b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pv A F G r m h b g d where
  vals : Prods A F G r h (8 * b) 8 g

/-- And its folds. -/
structure Po (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (h : Bool) (b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pv A F G r m h b g d where
  outs : ∀ e < 8, ∀ l < 3, g (200 + 3 * e + l) = limb (foldF (XF F G h) r A.s (8 * b + e)) l

/-- The place of the last pair `j`. -/
structure At1 (A : StageAt) (h : Bool) (j : Nat) (g : Nat → BitVec 64) : Prop where
  hj : j < A.k % 8
  g56 : g 56 = xB A h + BitVec.ofNat 64 (24 * (A.s + 2 * (8 * (A.k / 8) + j)))
  g57 : g 57 = oB A h + BitVec.ofNat 64 (24 * (8 * (A.k / 8) + j))
  g58 : g 58 = BitVec.ofNat 64 (24 * j)
  g62 : g 62 = xB A h + BitVec.ofNat 64 (24 * (A.s + 16 * (A.k / 8)) + 40)
  g64 : g 64 = oB A h + BitVec.ofNat 64 (192 * (A.k / 8) + 16)
  g65 : g 65 = BitVec.ofNat 64 (24 * (A.k % 8))

/-- **At the last pair `j`.** -/
structure Ps (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (h : Bool) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pc A F G r m h (8 * (A.k / 8) + j) g d where
  at1 : At1 A h j g

/-- And its product. -/
structure Pm (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (h : Bool) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ps A F G r m h j g d where
  vals : Prods A F G r h (8 * (A.k / 8) + j) 1 g

/-- At a cut of the run. -/
def AtS [Host] (k : Nat) (x : Cx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k x.m0 824 x.Out noH B P g st

/-- The read-only regions of every cut. -/
def rosB : List (Nat × Nat) := [(4, 40), (18, 16), (19, 24), (20, 32), (21, 16)]

end

public section

/-! ## Words and elements -/

section
variable {d : DataMem} {a : BitVec 64}

/-- Words in a row are data memory. -/
theorem mapped_words {n : Nat} {f : Nat → Nat} (h : ∀ j < n, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (f j)) {q : BitVec 64} (hq : InRange a (8 * n) q) : (d.get? q).isSome := by
  have h1 : (q - a).toNat < 8 * n := hq
  have := (h ((q - a).toNat / 8) (by omega)).1 ((q - a).toNat % 8) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod, BarFix.at_off] at this

/-- A limb of an element in memory. -/
theorem f192_word {n : Nat} {f : ℕ → F192} (h : F192sAt d a n f) {i l : Nat} (hi : i < n) (hl : l < 3) :
    WordAt d (a + BitVec.ofNat 64 (24 * i + 8 * l)) 8 (limb (f i) l).toNat := wordAt_of_bytes fun o ho ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, h i hi _ (by omega), f192Byte_limb _ hl ho]

theorem mapped_els {n : Nat} {f : ℕ → F192} (h : F192sAt d a n f) {q : BitVec 64} (hq : InRange a (24 * n) q) : (d.get? q).isSome := by
  have h1 : (q - a).toNat < 24 * n := hq
  have := h ((q - a).toNat / 24) (by omega) ((q - a).toNat % 24) (by omega)
  rw [Nat.div_add_mod, BarFix.at_off] at this
  rw [this]; rfl

end

variable [Kraken.Labels] {A : StageAt} {F G : ℕ → F192} {r : F192} {m : MachineData}

theorem nums (h : StagePre A F G r m) : 48 * A.k ≤ 2 ^ 64 ∧ 24 * A.N ≤ 2 ^ 64 := by
  have h1 := h.noWrap.2.2.1
  have h2 := h.le
  unfold NoWrap at h1
  omega

/-- The first input and the first output are apart, so the lengths leave room for the code's shifts. -/
theorem big (h : StagePre A F G r m) : A.k / 8 < 2 ^ 55 ∧ 2 * A.k < 2 ^ 59 := by
  have hn := nums h
  have hle := h.le
  by_cases h0 : A.k = 0
  · omega
  have h1 : A.fp.toNat + 24 * A.N ≤ 2 ^ 64 := h.noWrap.2.2.1
  have h2 : A.fo.toNat + 24 * A.k ≤ 2 ^ 64 := h.noWrapO.1
  have ap : ∀ q, InRange A.fo (24 * A.k) q → ¬ InRange A.fp (24 * A.N) q := fun q hq hq' ↦ (h.offR q (.inl hq)).1 (.inr (.inr (.inl hq')))
  have at' : ∀ {a b : BitVec 64}, a.toNat ≤ b.toNat → (b - a).toNat = b.toNat - a.toNat := fun h ↦ BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
  have self : ∀ {a : BitVec 64} {n : Nat}, 0 < n → InRange a n a := fun h ↦ by show (_ - _ : BitVec 64).toNat < _; rw [BitVec.sub_self]; exact h
  rcases Nat.le_total A.fp.toNat A.fo.toNat with hl | hl
  · have : ¬ (A.fo - A.fp).toNat < 24 * A.N := ap A.fo (self (by omega))
    rw [at' hl] at this
    omega
  · have : ¬ (A.fp - A.fo).toNat < 24 * A.k := fun hq ↦ ap A.fp hq (self (by omega))
    rw [at' hl] at this
    omega

/-- The environment's words. -/
theorem envW (h : StagePre A F G r m) : ∀ j < 5, WordAt m.dmem (A.env + BitVec.ofNat 64 (8 * j)) 8 ([A.fp.toNat, A.N, A.rp.toNat, A.bp.toNat, A.N].getD j 0) := fun j hj ↦ by
  obtain ⟨e0, e1, e2, e3, e4⟩ := h.env
  interval_cases j
  · rw [show A.env + BitVec.ofNat 64 (8 * 0) = A.env from BitVec.add_zero _]; exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- The range's words. -/
theorem argW (h : StagePre A F G r m) : ∀ j < 2, WordAt m.dmem (rspOf m + 8#64 + BitVec.ofNat 64 (8 * j)) 8 ([A.s, A.s + 2 * A.k].getD j 0) := fun j hj ↦ by
  interval_cases j
  · rw [show rspOf m + 8#64 + BitVec.ofNat 64 (8 * 0) = rspOf m + 8#64 from BitVec.add_zero _]; exact h.start
  · rw [BitVec.add_assoc]; exact h.stop

/-- **The run is a stretch of code.** -/
theorem good (h : StagePre A F G r m) : Good (cx A m) where
  stk := h.stack
  al := h.rule.align
  room := show 824 ≤ 920 by decide
  df := h.rule.df
  reads q hq := by
    refine ⟨?_, h.readOff q hq, fun ho ↦ (h.offR q ho).1 hq⟩
    rcases hq with hq | hq | hq | hq | (hq | hq | hq) | hq
    · exact mapped_words (n := 5) (envW h) hq
    · exact mapped_words (n := 3) h.scalar hq
    · exact mapped_els h.f hq
    · exact mapped_els h.b hq
    · exact mapped_words (n := 4) h.consts.tab4 hq
    · exact mapped_words (n := 2) h.consts.tab2 hq
    · exact BarFix.mapped h.consts.one.1 hq
    · exact mapped_words (n := 2) (argW h) hq
  owns q hq := ⟨h.mapped q hq, (h.offR q hq).2⟩

theorem gA_fixed : Fixed m 824 (gA A r m) := by
  have e : ∀ j < 18, gA A r m j = fixedG m 824 j := fun j hj ↦ ite_eq_left hj
  refine ⟨fun q ↦ (e q.idx (by cases q <;> decide)).trans (fixedG_reg _ _ q), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

theorem obj_of {a : BitVec 64} {n : Nat} (hw : NoWrap a n) (h0 : 0 < n) (hR : ∀ q, InRange a n q → A.R m q) : Obj (cx A m) a n :=
  ⟨hw, h0, fun _ hi ↦ hR _ (in_of hw hi)⟩

/-- The regions that every cut has. -/
theorem objB (h : StagePre A F G r m) {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A r m j) : ∀ p ∈ rosB, Obj (cx A m) (g p.1) p.2 := fun p hp ↦ by
  obtain ⟨n1, n2, -, -, n5⟩ := h.noWrap
  obtain ⟨c1, c2, -⟩ := h.consts.noWrap
  simp only [rosB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · show Obj _ (g 4) 40
    rw [hl 4 (by decide), show gA A r m 4 = A.env from (gA_fixed.regs .rsi).trans h.rsi]
    exact obj_of n1 (by decide) fun _ h ↦ .inl h
  · show Obj _ (g 18) 16
    rw [hl 18 (by decide)]
    exact obj_of (noWrap_sub (o := 8) n5 (by decide) (by decide)).1 (by decide) fun _ h ↦ .inr (.inr (.inr (.inr (.inr h))))
  · show Obj _ (g 19) 24
    rw [hl 19 (by decide)]; exact obj_of n2 (by decide) fun _ h ↦ .inr (.inl h)
  · show Obj _ (g 20) 32
    rw [hl 20 (by decide)]; exact obj_of c1 (by decide) fun _ h ↦ .inr (.inr (.inr (.inr (.inl (.inl h)))))
  · show Obj _ (g 21) 16
    rw [hl 21 (by decide)]; exact obj_of c2 (by decide) fun _ h ↦ .inr (.inr (.inr (.inr (.inl (.inr (.inl h))))))

/-- A cut's regions. -/
theorem regs1 (h : StagePre A F G r m) {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A r m j) {C : Cut2} (hC : regsC 824 C rosB [] = true) : Regs (cx A m) C g :=
  Regs.of (x := cx A m) hC (objB h hl) (fun _ hp ↦ by cases hp) fun _ hp ↦ by cases hp

theorem inX (h : StagePre A F G r m) (b : Bool) : NoWrap (xB A b) (24 * A.N) ∧ ∀ q, InRange (xB A b) (24 * A.N) q → A.R m q := by
  cases b
  · exact ⟨h.noWrap.2.2.1, fun _ h ↦ .inr (.inr (.inl h))⟩
  · exact ⟨h.noWrap.2.2.2.1, fun _ h ↦ .inr (.inr (.inr (.inl h)))⟩

theorem inO (h : StagePre A F G r m) (b : Bool) : NoWrap (oB A b) (24 * A.k) ∧ ∀ q, InRange (oB A b) (24 * A.k) q → A.O q := by
  cases b
  · exact ⟨h.noWrapO.1, fun _ h ↦ .inl h⟩
  · exact ⟨h.noWrapO.2.1, fun _ h ↦ .inr (.inl h)⟩

/-- And with the inputs from `i` on and the outputs from `o` on. -/
theorem regs2 (h : StagePre A F G r m) {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A r m j) {b : Bool} {i c o c' : Nat} (hi : i + c ≤ A.N) (h0 : 0 < c) (ho : o + c' ≤ A.k) (h0' : 0 < c')
    (h56 : g 56 = xB A b + BitVec.ofNat 64 (24 * i)) (h57 : g 57 = oB A b + BitVec.ofNat 64 (24 * o)) {C : Cut2}
    (hC : regsC 824 C (rosB ++ [(56, 24 * c)]) [(57, 24 * c')] = true) : Regs (cx A m) C g := by
  refine Regs.of (x := cx A m) hC (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦ ?_
  · rcases List.mem_append.mp hp with hp | hp
    · exact objB h hl p hp
    · rw [List.mem_singleton.mp hp]
      show Obj _ (g 56) _
      obtain ⟨hw, hR⟩ := inX h b
      rw [h56]
      refine ⟨(noWrap_sub hw (show 24 * i + 24 * c ≤ 24 * A.N by omega) (by omega)).1, by omega, fun u hu ↦ ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hR _ (in_of hw (by omega))
  · rw [List.mem_singleton.mp hp]
    show WObj _ (g 57) _
    obtain ⟨hw, hO⟩ := inO h b
    rw [h57]
    refine ⟨(noWrap_sub hw (show 24 * o + 24 * c' ≤ 24 * A.k by omega) (by omega)).1, by omega, fun u hu ↦ ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hO _ (in_of hw (by omega))
  · exact absurd ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hp').symm) hne

/-! ## The folded elements -/

/-- Elements stay where memory changes only on the stack and on bytes apart from them. -/
theorem els_keep (h : StagePre A F G r m) {d d' : DataMem} {a : BitVec 64} {n : Nat} {f : ℕ → F192} (hO : ∀ i < 24 * n, A.O (a + BitVec.ofNat 64 i)) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' fun q ↦ scratch m 920 q ∨ W q) (hW : ∀ i < 24 * n, ¬ W (a + BitVec.ofNat 64 i)) (hf : F192sAt d a n f) : F192sAt d' a n f := fun j hj i hi ↦
  (hs _ fun hn ↦ hn.elim (fun hn ↦ (h.offR _ (hO _ (by omega))).2 (LibcWitness.scratch_scratchRet hn)) (hW _ (by omega))).trans (hf j hj i hi)

/-- **More elements**: `c` from element `n` on. -/
theorem Made.ext (h : StagePre A F G r m) {b : Bool} {n c : Nat} (hn : n + c ≤ A.k) {d d' : DataMem} (hM : Made A F G r b n d)
    (hs : SameOutside d d' fun q ↦ scratch m 920 q ∨ InRange (oB A b + BitVec.ofNat 64 (24 * n)) (24 * c) q)
    (hv : ∀ i < 24 * c, d'.get? (oB A b + BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 i) = some (f192Byte (foldF (XF F G b) r A.s (n + i / 24)) (i % 24))) : Made A F G r b (n + c) d' := by
  have hN := (nums h).1
  have off : ∀ q, InRange (oB A b + BitVec.ofNat 64 (24 * n)) (24 * c) q → InRange (oB A b) (24 * A.k) q := fun q hq ↦ by
    have h1 : (q - (oB A b + BitVec.ofNat 64 (24 * n))).toNat < 24 * c := hq
    have h2 : q = oB A b + BitVec.ofNat 64 (24 * n + (q - (oB A b + BitVec.ofNat 64 (24 * n))).toNat) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BarFix.at_off]
    rw [h2]
    exact inRange_ofNat (by omega) (by omega)
  have new : ∀ f : ℕ → F192, f = foldF (XF F G b) r A.s → F192sAt d (oB A b) n f → F192sAt d' (oB A b) (n + c) f := fun f hf hd j hj i hi ↦ by
    by_cases hj' : j < n
    · refine (hs _ fun hq ↦ hq.elim (fun hq ↦ (h.offR _ ((inO h b).2 _ (inRange_ofNat (show 24 * j + i < 24 * A.k by omega) (by omega)))).2 (LibcWitness.scratch_scratchRet hq)) fun hq ↦ ?_).trans (hd j hj' i hi)
      have h1 : ((oB A b + BitVec.ofNat 64 (24 * j + i)) - (oB A b + BitVec.ofNat 64 (24 * n))).toNat < 24 * c := hq
      have h2 : (oB A b + BitVec.ofNat 64 (24 * j + i)) - (oB A b + BitVec.ofNat 64 (24 * n)) = BitVec.ofNat 64 (24 * j + i) - BitVec.ofNat 64 (24 * n) := by
        generalize oB A b = u
        bv_omega
      rw [h2, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 24 * n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 24 * j + i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)] at h1
      omega
    · have := hv (24 * (j - n) + i) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * n + (24 * (j - n) + i) = 24 * j + i by omega, show (24 * (j - n) + i) / 24 = j - n by omega,
        show (24 * (j - n) + i) % 24 = i by omega, show n + (j - n) = j by omega] at this
      rw [this, hf]
  cases b
  · exact ⟨new _ rfl hM.1, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · refine ⟨els_keep h (fun i hi ↦ .inl (inRange_ofNat hi (by show 24 * A.k ≤ _; omega))) hs (fun i hi hq ↦ ?_) hM.1, new _ rfl hM.2⟩
    exact ((h.apart _).1 (inRange_ofNat (show i < 24 * A.k from hi) (by omega))).1 (off _ hq)

/-- No new ones. -/
theorem Made.keep (h : StagePre A F G r m) {b : Bool} {n : Nat} (hn : n ≤ A.k) {d d' : DataMem} (hM : Made A F G r b n d) (hs : SameOutside d d' (scratch m 920)) : Made A F G r b n d' :=
  Made.ext h (c := 0) hn hM (hs.mono fun _ h ↦ .inl h) fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

omit [Kraken.Labels] in
/-- The first array done is the second half's start. -/
theorem Made.next {d : DataMem} (hM : Made A F G r false A.k d) : Made A F G r true 0 d := ⟨hM.1, hM.2⟩

/-! ## The values -/

theorem turn_eval {env : Env} (s : Sym) : (turn s).eval env = s.eval env := by
  fun_induction turn s with
  | case1 a b iha ihb => simp only [Sym.eval, iha, ihb]
  | case2 a j => simp only [Sym.eval, clmul64]; exact ProverAsm.Bus.X64.ProductsInto.Kernel.pl_comm _ _
  | case3 a j => simp only [Sym.eval, clmulhi64]; exact ProverAsm.Bus.X64.ProductsInto.Kernel.ph_comm _ _
  | case4 => rfl

/-- **The loads of the inputs** at region `6`. -/
theorem loads_of (h : StagePre A F G r m) {env : Env} {d : MachineData} (hd : env.mem0 = d.dmem) (hK : Keep (cx A m) d) {b : Bool} {i : Nat} (h6 : env.base 6 = xB A b + BitVec.ofNat 64 (24 * i))
    {c : Nat} (hi : i + c ≤ A.N) : ∀ j < c, ∀ l < 3, env.load 6 (24 * j + 8 * l) 8 = ChunkWalk.limb (XF F G b (i + j)).toE l := fun j hj l hl ↦ by
  have hf : F192sAt m.dmem (xB A b) A.N (XF F G b) := by cases b <;> [exact h.f; exact h.b]
  have hf' : F192sAt d.dmem (xB A b) A.N (XF F G b) := fun j hj o ho ↦
    (hK.read (good h) ((inX h b).2 _ (in_of (inX h b).1 (show 24 * j + o < 24 * A.N by omega)))).trans (hf j hj o ho)
  refine load_word (b := xB A b + BitVec.ofNat 64 (24 * (i + j) + 8 * l)) ?_ ?_
  · rw [h6, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + (24 * j + 8 * l) = 24 * (i + j) + 8 * l by omega]
  · rw [hd, limb_toE]
    exact f192_word hf' (by omega) hl

/-- **The products' coefficients**, from an edge's words. -/
theorem prods_of {env : Env} {σ : List (Nat × Sym)} {b : Bool} {p c : Nat} (hr : ∀ l < 3, env.vars (35 + l) = ChunkWalk.limb r.toE l)
    (hL : ∀ j < 2 * c, ∀ l < 3, env.load 6 (24 * j + 8 * l) 8 = ChunkWalk.limb (XF F G b (A.s + 2 * p + j)).toE l)
    (s1 : ∀ e < c, ∀ l < 3, sv σ (100 + 3 * (2 * e) + l) = .load 6 (48 * e + 8 * l) 8)
    (s2 : ∀ e < c, ∀ l < 3, acEq 3 (turn (sv σ (150 + 6 * e + 2 * l))) (net l cl rL (dL e)) = true ∧
      acEq 3 (turn (sv σ (150 + 6 * e + 2 * l + 1))) (net l ch rL (dL e)) = true) : Prods A F G r b p c (gOf σ env) := by
  refine ⟨fun e he l hl ↦ ?_, fun e he l hl ↦ ?_⟩
  · show (sv σ _).eval env = _
    rw [s1 e he l hl]
    show env.load 6 (48 * e + 8 * l) 8 = _
    rw [show 48 * e + 8 * l = 24 * (2 * e) + 8 * l by omega, hL _ (by omega) l hl, limb_toE, show A.s + 2 * p + 2 * e = A.s + 2 * (p + e) by omega]
  · show red ((sv σ _).eval env) ((sv σ _).eval env) = _
    rw [← turn_eval, ← turn_eval (sv σ (150 + 6 * e + 2 * l + 1)), acEq_eval _ _ _ (s2 e he l hl).1, acEq_eval _ _ _ (s2 e he l hl).2]
    refine net_red (r := rL) (d := dL e) hr (fun l hl ↦ ?_) hl
    show BinOp.apply .xor .W64 (env.load 6 (48 * e + 8 * l) 8) (env.load 6 (48 * e + 24 + 8 * l) 8) = _
    rw [xor64, limb_add, show 48 * e + 8 * l = 24 * (2 * e) + 8 * l by omega, show 48 * e + 24 + 8 * l = 24 * (2 * e + 1) + 8 * l by omega,
      hL _ (by omega) l hl, hL _ (by omega) l hl, show A.s + 2 * p + 2 * e = A.s + 2 * (p + e) by omega, show A.s + 2 * p + (2 * e + 1) = A.s + 2 * (p + e) + 1 by omega]

omit [Kraken.Labels] in
/-- **A fold's limb**: the first input's, and the product's. -/
theorem fold_limb (X : ℕ → F192) (r : F192) (s j l : ℕ) :
    limb (foldF X r s j) l = limb (X (s + 2 * j)) l ^^^ ChunkWalk.limb (r.toE * ((X (s + 2 * j)).toE + (X (s + 2 * j + 1)).toE)) l := by
  rw [← limb_toE, toE_foldF, interp_limb, limb_toE]

theorem scalar_low {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A r m j) : ∀ l < 3, g (35 + l) = ChunkWalk.limb r.toE l := fun l hl' ↦ by
  rw [hl _ (by omega), limb_toE]
  interval_cases l <;> rfl

end

end ProverX64V3Clmul.Whir.FoldMsg.Stage
