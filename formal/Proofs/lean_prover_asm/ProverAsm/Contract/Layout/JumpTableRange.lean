module

public import ProverAsm.Contract.Commit.TransformJobs
public import ProverAsm.Bus.X64.LayoutTables.Contract
import ProverAsm.Heavy

/-!
# The jump tables' ELF facts from the range of the linked addresses

`GatheredJtElf` and `ValueColumnJtElf` ask that each entry's 32-bit offset sign-extends to its arm's distance from the
table. `gatheredJtElf_of_range` and `valueColumnJtElf_of_range` give them from a test on addresses (`JtInRange`): each
arm's address less the table's, as integers, is at least `-2^31` and less than `2^31`. The linked-host checks compare a
table's word with the distance truncated to 32 bits, which says nothing of the range: the range is a test of its own.
-/

namespace ProverAsm.Contract.Layout

open ProverAsm.Contract.Commit.TransformJobs (gatheredArms GatheredJtElf)
open ProverAsm.Bus.X64.LayoutTables (valueColumnArms valueColumnJtLabel ValueColumnJtElf)

@[expose] public section

/-- The distance from `t` to `a`, as addresses, fits an `i32`. -/
def Rel32InRange (a t : BitVec 64) : Prop :=
  -2 ^ 31 ≤ (a.toNat : Int) - t.toNat ∧ (a.toNat : Int) - t.toNat < 2 ^ 31

/-- Each arm of the jump table `t` is within an `i32` of it. -/
def JtInRange [Kraken.Labels] (t : Label) (arms : List Label) : Prop :=
  ∀ l ∈ arms, Rel32InRange (Kraken.label! l).toBitVec (Kraken.label! t).toBitVec

/-- **A distance in range survives its truncation**: the low 32 bits of `a - t`, sign-extended and added to `t`, are
`a`. -/
theorem add_signExtend_of_inRange {a t : BitVec 64} (h : Rel32InRange a t) :
    t + ((a - t).setWidth 32).signExtend 64 = a := by
  obtain ⟨h1, h2⟩ := h
  have ha := a.isLt
  have ht := t.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide, BitVec.toNat_setWidth,
    BitVec.toNat_sub]
  split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem getD_mem {arms : List Label} {i : Nat} (hi : i < arms.length) : arms.getD i "" ∈ arms := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

/-- **`GatheredPass::run`'s jump table's ELF facts**, from the range. -/
theorem gatheredJtElf_of_range [Kraken.Labels] (h : JtInRange ".LJTI627_0" gatheredArms) : GatheredJtElf :=
  fun _ hi => add_signExtend_of_inRange (h _ (getD_mem hi))

/-- **`value_column`'s jump table's ELF facts**, from the range. -/
theorem valueColumnJtElf_of_range [Kraken.Labels] (h : JtInRange valueColumnJtLabel valueColumnArms) :
    ValueColumnJtElf :=
  fun _ hi => add_signExtend_of_inRange (h _ (getD_mem hi))

/-! The bounds are the exact ones: the two last distances in range, and the next ones, at which the entry's offset gives
another address. -/

example : Rel32InRange 0x80000000 1 ∧ Rel32InRange 0 0x80000000 := by
  unfold Rel32InRange; decide
example : ¬ Rel32InRange 0x80000000 0 ∧ (0 : BitVec 64) + ((0x80000000 - 0 : BitVec 64).setWidth 32).signExtend 64 ≠
    0x80000000 := by
  unfold Rel32InRange; decide
example : ¬ Rel32InRange 0 0x80000001 ∧
    (0x80000001 : BitVec 64) + ((0 - 0x80000001 : BitVec 64).setWidth 32).signExtend 64 ≠ 0 := by
  unfold Rel32InRange; decide

end

#guard_axioms gatheredJtElf_of_range
#guard_axioms valueColumnJtElf_of_range

end ProverAsm.Contract.Layout
