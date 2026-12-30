module

public import ProverX64V3Clmul.Execute.WalkMem.Callees

/-!
# How many pages a `Mem` has

The pages are apart in the 64-bit address space, each of `2 ^ 21` bytes: at most `2 ^ 43` of them (`pages_le`), and so at most `2 ^ 59` cells are used (`used_le`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem)
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverAsm.Model.Hints (GPow)

public section

variable {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}

/-- **At most `2 ^ 43` pages.** -/
theorem pages_le (h : Disjoint (memRegions ma hm x)) : x.pages ≤ 2 ^ 43 := by
  have hs : (pageRegs hm.pg x.pages).Sublist (memRegions ma hm x) := by
    refine .cons _ ?_
    unfold MemHdrs.blocks
    simp only [List.append_assoc]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hp := List.pairwise_iff_getElem.mp (h.2.sublist hs)
  have hap : ∀ i j, i < j → j < x.pages → Apart (hm.pg i) pageBytes (hm.pg j) pageBytes := fun i j hij hj ↦ by
    have := hp i j (by simp [pageRegs]; omega) (by simp [pageRegs]; omega) hij
    simpa [pageRegs] using this
  have hb : pageBytes = 2 ^ 21 := by decide
  let f : Fin x.pages → Fin (2 ^ 43) := fun i ↦ ⟨(hm.pg i).toNat / 2 ^ 21, by have := (hm.pg i).isLt; omega⟩
  have hne : ∀ i j : Fin x.pages, i.val < j.val → f i ≠ f j := fun i j hij he ↦ by
    have h1 := hap i j hij j.isLt
    unfold Apart at h1
    rw [hb] at h1
    have h2 : (hm.pg i).toNat / 2 ^ 21 = (hm.pg j).toNat / 2 ^ 21 := congrArg Fin.val he
    omega
  have hf : Function.Injective f := fun i j he ↦ by
    rcases Nat.lt_trichotomy i.val j.val with h1 | h1 | h1
    · exact absurd he (hne i j h1)
    · exact Fin.ext h1
    · exact absurd he.symm (hne j i h1)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- **At most `2 ^ 59` cells used.** -/
theorem used_le (h : Disjoint (memRegions ma hm x)) (hu : x.used ≤ pageCells * x.pages) : x.used ≤ 2 ^ 59 := by
  have h1 := pages_le h
  have h2 : pageCells = 65536 := rfl
  rw [h2] at hu
  omega

end

#guard_axioms used_le

end ProverX64V3Clmul.Execute.WalkMem
