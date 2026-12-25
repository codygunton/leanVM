module

public import ProverX64V3Clmul.Execute.WalkMem.MemCall
public import ProverX64V3Clmul.Hints.Dlog.Ends

/-!
# The baby table's blocks are not empty

`babyBlocksPos : BabyBlocksPos`: `bounded_dlog`'s baby table (`babyTable`, sound by
`babyTable_inv`) has indices of a power of two of slots, at least `2`, so each of its blocks (the
strides' `8 cap` bytes, `cap ≠ 0`, the indices' `16 n` and `n` bytes) has a byte.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Hints (GPowHdr IndexHdr)
open ProverAsm.Model.Hints (babyTable)

/-- An index of a power of two of slots, `2^e` with `0 < e`, has slots. -/
theorem slots_pos {t : ProverAsm.Model.Hints.Index} (h : t.WF) : 0 < t.slots.size := by
  obtain ⟨e, -, he⟩ := h.pow
  rw [he]
  exact Nat.two_pow_pos e

/-- **The baby table's blocks are not empty.** -/
public theorem babyBlocksPos : BabyBlocksPos := by
  intro h hcap b hb
  have hi := Hints.DlogProof.babyTable_inv
  have h1 := slots_pos hi.index_wf
  have h2 := slots_pos hi.coarse_wf
  have hc : 0 < h.cap.toNat := by
    rcases Nat.eq_zero_or_pos h.cap.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hcap
    · exact h0
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

#guard_axioms babyBlocksPos

end ProverX64V3Clmul.Execute.WalkMem
