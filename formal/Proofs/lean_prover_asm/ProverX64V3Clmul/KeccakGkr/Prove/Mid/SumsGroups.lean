module

public import ProverAsm.Model.KeccakGkr.Open.Model

/-!
# `step_sums`' groups: their sizes

`stepGroups_len`: every group of `step_sums` has `1`, `2`, `4` or `8` slots, the slot counts of
`fold_group::<N>`'s instances (`groupChunks`: `N = 8`, `16`, `32`, `64`, `8` columns a slot).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

public section

theorem min8_pow (n : Nat) : min 8 (2 ^ n) = 1 ∨ min 8 (2 ^ n) = 2 ∨ min 8 (2 ^ n) = 4 ∨
    min 8 (2 ^ n) = 8 := by
  by_cases h : n < 3
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> decide
  · exact .inr (.inr (.inr (Nat.min_eq_left
      (Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))))))

/-- **`splitGroups`' groups have `1`, `2`, `4` or `8` slots.** -/
theorem splitGroups_len : ∀ fuel (xs : List Nat), ∀ g ∈ ProverAsm.Model.KeccakGkr.splitGroups fuel xs,
    g.length = 1 ∨ g.length = 2 ∨ g.length = 4 ∨ g.length = 8
  | 0, _, g, h => by simp [ProverAsm.Model.KeccakGkr.splitGroups] at h
  | _ + 1, [], g, h => by simp [ProverAsm.Model.KeccakGkr.splitGroups] at h
  | fuel + 1, a :: rest, g, h => by
    simp only [ProverAsm.Model.KeccakGkr.splitGroups, List.mem_cons] at h
    rcases h with rfl | h
    · have hle : 2 ^ Nat.log2 (a :: rest).length ≤ (a :: rest).length :=
        Nat.log2_self_le (by simp)
      rw [List.length_take, Nat.min_eq_left (Nat.le_trans (Nat.min_le_right _ _) hle)]
      exact min8_pow _
    · exact splitGroups_len fuel _ g h

/-- **`step_sums`' groups have `1`, `2`, `4` or `8` slots.** -/
theorem stepGroups_len {ws : List (Array LeanVM.Parameters.E)} {g : Nat × List Nat}
    (h : g ∈ ProverAsm.Model.KeccakGkr.stepGroups ws) :
    g.2.length = 1 ∨ g.2.length = 2 ∨ g.2.length = 4 ∨ g.2.length = 8 := by
  simp only [ProverAsm.Model.KeccakGkr.stepGroups, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, grp, hgrp, rfl⟩ := h
  exact splitGroups_len _ _ _ hgrp

/-- `fold_group`'s column count for a group of `1`, `2`, `4` or `8` slots: `8` a slot. -/
theorem groupChunks_eq {len : Nat} (h : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8) :
    ProverAsm.Model.KeccakGkr.groupChunks len = 8 * len := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- A group's row: `64` weights a slot. -/
theorem groupRow_size (w : Array LeanVM.Parameters.E) (s : List Nat) :
    (ProverAsm.Model.KeccakGkr.groupRow w s).size = 64 * s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [ProverAsm.Model.KeccakGkr.groupRow, List.flatMap_cons, List.size_toArray,
      List.length_append, List.length_map, List.length_range, List.length_cons] at ih ⊢
    rw [ih]; omega

end

end ProverX64V3Clmul.KeccakGkr.Prove
