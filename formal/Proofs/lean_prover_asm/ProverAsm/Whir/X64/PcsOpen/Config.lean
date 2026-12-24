module

public import ProverAsm.Contract.Whir.PcsOpen

/-!
# `pcs::open`'s configuration: `WHIR_QUERIES` and the ladder

`verifier::derive_config(μ, ρ)` (inlined into `pcs::open`) reads entry `15 (ρ - 1) + (μ - 16)` of
`WHIR_QUERIES` (`slotIdx`), builds the ladder's rate exponents and folds, and fails when the counts
and the folds differ in length. On an admissible `(μ, ρ)` the pinned table's entry is the
specification's `queryTable` entry (`slot_queries`), its length the ladder's (`slot_length`), so
`Whir.ladder μ ρ` is the levels the call builds (`ladder_eq`) and the error path is dead. Each fact
is a `decide +kernel` over the 60 admissible pairs on the literal table (`queriesSlots`,
`queriesSlices`): a fact about the pinned image (rule 38, kind (b)).
-/

namespace ProverAsm.Whir.X64.PcsOpen

open LeanVM.Parameters ProverAsm.Contract.Whir

@[expose] public section

/-- The entry of `WHIR_QUERIES` the code reads at `(μ, ρ)`. -/
def slotIdx (μ ρ : Nat) : Nat := 15 * (ρ - 1) + (μ - 16)

/-- The query counts of entry `k`, as the pinned arrays hold them. -/
def slotQueries (k : Nat) : List Nat := (querySlot k).2

/-- The specification's query counts at `(μ, ρ)`. -/
def specQueries (μ ρ : Nat) : List Nat := (Whir.queryTable.getD (ρ - 1) []).getD (μ - Whir.minLogStack) []

/-- An admissible pair is one of the 60 the table indexes. -/
theorem admissible_iff {μ ρ : Nat} :
    Whir.Admissible μ ρ ↔ ∃ i : Fin 15, ∃ j : Fin 4, μ = 16 + i.val ∧ ρ = 1 + j.val := by
  unfold Whir.Admissible Whir.minLogStack Whir.maxLogStack
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨μ - 16, by omega⟩, ⟨ρ - 1, by omega⟩, by simp only; omega, by simp only; omega⟩
  · rintro ⟨i, j, rfl, rfl⟩
    have := i.isLt; have := j.isLt
    omega

/-- The table's 60 entries are the specification's counts. -/
theorem slot_queries_all :
    ∀ i : Fin 15, ∀ j : Fin 4,
      slotQueries (slotIdx (16 + i.val) (1 + j.val)) = specQueries (16 + i.val) (1 + j.val) := by
  decide +kernel

/-- The ladder's levels and the counts agree in length on the 60 entries. -/
theorem slot_length_all :
    ∀ i : Fin 15, ∀ j : Fin 4,
      (Whir.ladderShape (16 + i.val) (1 + j.val)).length = (slotQueries (slotIdx (16 + i.val) (1 + j.val))).length := by
  decide +kernel

/-- Every entry is in the table: `slotIdx` below 60. -/
theorem slotIdx_lt {μ ρ : Nat} (h : Whir.Admissible μ ρ) : slotIdx μ ρ < queriesSlots.length := by
  obtain ⟨i, j, rfl, rfl⟩ := admissible_iff.mp h
  have := i.isLt; have := j.isLt
  show 15 * (1 + j.val - 1) + (16 + i.val - 16) < 60
  omega

/-- **The pinned entry is the specification's counts.** -/
theorem slot_queries {μ ρ : Nat} (h : Whir.Admissible μ ρ) : slotQueries (slotIdx μ ρ) = specQueries μ ρ := by
  obtain ⟨i, j, rfl, rfl⟩ := admissible_iff.mp h
  exact slot_queries_all i j

/-- **The pinned entry has the ladder's length**, so `derive_config`'s check passes. -/
theorem slot_length {μ ρ : Nat} (h : Whir.Admissible μ ρ) :
    (Whir.ladderShape μ ρ).length = (slotQueries (slotIdx μ ρ)).length := by
  obtain ⟨i, j, rfl, rfl⟩ := admissible_iff.mp h
  exact slot_length_all i j

/-- **The ladder the call builds**: the geometry with the pinned entry's counts. -/
theorem ladder_eq {μ ρ : Nat} (h : Whir.Admissible μ ρ) :
    Whir.ladder μ ρ = some (List.zipWith (fun (g : Nat × Nat) q ↦ ⟨g.1, g.2, q⟩) (Whir.ladderShape μ ρ)
      (slotQueries (slotIdx μ ρ))) := by
  have hl := slot_length h
  rw [slot_queries h] at hl ⊢
  unfold Whir.ladder
  rw [if_pos h]
  simp only [specQueries] at hl ⊢
  rw [if_pos hl]

end

end ProverAsm.Whir.X64.PcsOpen
