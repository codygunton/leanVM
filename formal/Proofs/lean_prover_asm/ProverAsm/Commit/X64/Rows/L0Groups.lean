module

public import ProverAsm.Commit.X64.Rows.L0Handoff
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The positions of the L0 groups, and the size of a sub-block

`l0Positions_facts`: the leaves of the queries' groups are some, ascending, of the domain, and at most `2 ^ N`.
`subBlock_small`: a sub-block of `rows`' rebuild has at most `2 ^ 55` words.
-/

namespace Deployment.C4.Target

open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 LeanVM.Parameters
open ProverAsm.Model.Merkle

public section

theorem l0Positions_facts (logN ρ : Nat) (w : List K) {qs : List Nat} (hqs : qs ≠ []) (hq : ∀ q ∈ qs, q < 2 ^ (logN - 6 + ρ)) :
    0 < (l0Positions logN ρ w qs).length ∧ (l0Positions logN ρ w qs).Pairwise (· ≤ ·) ∧
      (∀ q ∈ l0Positions logN ρ w qs, q < 2 ^ (logN - 6 + ρ)) ∧
      (l0Positions logN ρ w qs).length ≤ 2 ^ (logN - 6 + ρ) := by
  have hmem : ∀ q, q ∈ l0Positions logN ρ w qs ↔ ∃ p ∈ qs, q >>> ProverAsm.Statement.Commit.cutOf (logN - 6 + ρ) =
      p >>> ProverAsm.Statement.Commit.cutOf (logN - 6 + ρ) := fun q => CutTree.mem_groupPositions _ qs q
  have hsort : (l0Positions logN ρ w qs).Pairwise (· < ·) := CutTree.groupPositions_sorted _ qs
  have hlt : ∀ q ∈ l0Positions logN ρ w qs, q < 2 ^ (logN - 6 + ρ) := fun q h => by
    obtain ⟨p, hp, he⟩ := (hmem q).mp h
    have hc : ProverAsm.Statement.Commit.cutOf (logN - 6 + ρ) ≤ logN - 6 + ρ := by
      unfold ProverAsm.Statement.Commit.cutOf
      split <;> omega
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at he
    have h1 : 2 ^ (logN - 6 + ρ) = 2 ^ (logN - 6 + ρ - ProverAsm.Statement.Commit.cutOf (logN - 6 + ρ)) *
        2 ^ ProverAsm.Statement.Commit.cutOf (logN - 6 + ρ) := by rw [← Nat.pow_add, Nat.sub_add_cancel hc]
    rw [h1, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), he, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← h1]
    exact hq p hp
  refine ⟨?_, hsort.imp Nat.le_of_lt, hlt, ?_⟩
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil qs hqs
    exact List.length_pos_of_mem ((hmem p).mpr ⟨p, hp, rfl⟩)
  · have hnd : (l0Positions logN ρ w qs).Nodup := hsort.imp Nat.ne_of_lt
    have := (List.subperm_of_subset hnd fun q h => List.mem_range.mpr (hlt q h)).length_le
    rwa [List.length_range] at this

theorem subBlock_small {T N n s : Nat} (hn : n ≤ 64) : n * 2 ^ (N - planDeepStart T N n s) ≤ 2 ^ 55 := by
  have h1 : planFit (2 ^ 18) n < 19 := ProverAsm.Commit.X64.Keep.planFit_lt (Nat.le_refl _)
  have h2 : planFit (2 ^ 17) n < 19 := ProverAsm.Commit.X64.Keep.planFit_lt (by decide)
  have h3 : N - planDeepStart T N n s ≤ 18 := by
    unfold planDeepStart
    simp only
    split <;> omega
  calc n * 2 ^ (N - planDeepStart T N n s) ≤ 64 * 2 ^ 18 := Nat.mul_le_mul hn (Nat.pow_le_pow_right (by decide) h3)
    _ ≤ 2 ^ 55 := by decide

end

#guard_axioms l0Positions_facts
#guard_axioms subBlock_small

end Deployment.C4.Target
