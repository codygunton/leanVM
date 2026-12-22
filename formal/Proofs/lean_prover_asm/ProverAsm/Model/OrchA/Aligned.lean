module

public import ProverAsm.Model.OrchA.Fits
import ProverAsm.Heavy
public meta import Spec.Verifier.Layout

/-!
# The stack's blocks are aligned

`stackOffsets_aligned`: `stackOffsets` lays the blocks out largest first (its `mergeSort`), so each
block's offset is a sum of blocks at least as large, a multiple of its own size, and the block
ends within `2^log2Ceil` of the total. `slots_ok`: the columns on a slot of `q_keccak` are
`KECCAK`'s, on one of its `64` slots. Together they give the alignment of `placementsOf`'s blocks
(`LayoutAligned`), still to state.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- Block `i` of size `2^f i`, placed in `acc`, starts at a multiple of its size and ends before
`acc.2`. -/
def Placed (f : Nat → Nat) (acc : List Nat × Nat) (i : Nat) : Prop :=
  2 ^ f i ∣ acc.1.getD i 0 ∧ acc.1.getD i 0 + 2 ^ f i ≤ acc.2

/-- **Placing blocks largest first keeps each placed.** -/
theorem foldl_placed (f : Nat → Nat) : ∀ (l : List Nat) (acc : List Nat × Nat),
    l.Pairwise (fun i j ↦ f j ≤ f i) → (∀ j ∈ l, 2 ^ f j ∣ acc.2) →
    (∀ j ∈ l, j < acc.1.length) → ∀ i, (i ∈ l ∨ Placed f acc i) →
      Placed f (l.foldl (fun (acc : List Nat × Nat) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ f i)) acc) i
  | [], _, _, _, _, i, h => by simpa using h
  | j :: l, acc, hp, hd, hl, i, h => by
    rw [List.foldl_cons]
    have hpj := List.pairwise_cons.1 hp
    refine foldl_placed f l _ hpj.2 (fun j' hj' ↦ ?_) (fun j' hj' ↦ ?_) i ?_
    · have h1 : 2 ^ f j' ∣ 2 ^ f j := Nat.pow_dvd_pow 2 (hpj.1 j' hj')
      exact Nat.dvd_add (hd j' (.tail _ hj')) h1
    · simpa using hl j' (.tail _ hj')
    · by_cases hi : i ∈ l
      · exact .inl hi
      · right
        have hjlt := hl j (.head _)
        by_cases hij : i = j
        · subst hij
          refine ⟨?_, ?_⟩ <;>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hjlt, Option.getD_some]
          · exact hd i (.head _)
          · exact le_rfl
        · have hP : Placed f acc i := by
            rcases h with h | h
            · rcases List.mem_cons.1 h with rfl | h
              · exact absurd rfl hij
              · exact absurd h hi
            · exact h
          obtain ⟨h1, h2⟩ := hP
          refine ⟨?_, ?_⟩ <;>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hij)] at h1 h2 ⊢
          · exact h1
          · exact le_trans h2 (Nat.le_add_right _ _)

/-- **`stackOffsets` aligns its blocks**: block `i`'s offset is a multiple of `2^size`, and the
block ends within `2^` the log-size. -/
theorem stackOffsets_aligned (sizes : List Nat) {i : Nat} (hi : i < sizes.length) :
    2 ^ sizes.getD i 0 ∣ (stackOffsets sizes).1.getD i 0 ∧
      (stackOffsets sizes).1.getD i 0 + 2 ^ sizes.getD i 0 ≤ 2 ^ (stackOffsets sizes).2 := by
  unfold stackOffsets
  dsimp only
  generalize hord : List.mergeSort (List.range sizes.length) _ = order
  have hperm : order.Perm (List.range sizes.length) := by
    rw [← hord]; exact List.mergeSort_perm _ _
  have hsorted : order.Pairwise fun i j ↦ sizes.getD j 0 ≤ sizes.getD i 0 := by
    rw [← hord]
    refine (List.pairwise_mergeSort (fun a b c ↦ ?_) (fun a b ↦ ?_) _).imp fun {a b} h ↦ ?_
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h; omega
  have hP := foldl_placed (fun i ↦ sizes.getD i 0) order (List.replicate sizes.length 0, 0) hsorted
    (fun _ _ ↦ Nat.dvd_zero _)
    (fun j hj ↦ by simpa using List.mem_range.1 (hperm.mem_iff.1 hj)) i
    (.inl (hperm.mem_iff.2 (List.mem_range.2 hi)))
  refine ⟨hP.1, le_trans hP.2 ?_⟩
  rw [log2Ceil_eq_clog]
  exact Nat.le_pow_clog (by decide) _

/-- The columns on a slot of `q_keccak` are `KECCAK`'s, on one of `64` slots. -/
theorem slots_ok : (List.range 210).all (fun c ↦ match keccakSlot c with
    | some s => decide (73 ≤ c ∧ s < 64)
    | none => true) = true := by heavy_decide

end

end ProverAsm.Model.OrchA
