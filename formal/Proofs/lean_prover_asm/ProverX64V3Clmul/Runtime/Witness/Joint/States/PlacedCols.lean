import ProverX64V3Clmul.Runtime.Witness.Joint.States.CommitValues
import ProverAsm.Heavy

/-!
# The committed columns are in the stack

For the values of `CommitValues.lean`:

- `placed_col`: a column that the specification's layout places is in the stack `q`, word by word from its placement's index on, and ends in it. This holds for a column on a slot of `q_keccak` too.
- `col_len`: the number of words of each column. `spare_iff`: the columns with no placement are the 63 virtual ones, 116 to 178.
-/

namespace ProverAsm.Witness.CommitTwo

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.Witness.Columns
open ProverAsm.Witness.BusTwo ProverAsm.Witness.SmallInput

set_option maxRecDepth 100000

/-- The numbers of variables of the 210 columns. -/
def kaps : List Nat := columnKappas 2 1 [0, 0, 0, 0, 0, 9]

variable {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K}

theorem kappas_of (h : Honest W) : kappasOf W.layout = kaps := by unfold kappasOf kaps; rw [h.memory, h.code.2, h.heights]

theorem kaps_len : kaps.length = 210 := columnKappas_length _ _ _

theorem places_of (h : Honest W) : W.layout.placements = (placementsOf kaps).1 := by
  obtain ⟨-, -, -, -, hP⟩ := ProverAsm.Model.Layout.buildLayout_some h.layout
  rw [← show _ = W.layout.placements from congrArg Prod.fst hP, h.heights, h.code.2]
  rfl

theorem places_len (h : Honest W) : W.layout.placements.length = 210 := by rw [places_of h, placementsOf_length, kaps_len]

theorem spare_kaps : ∀ c < 210, ((keccakSlot c).isNone ∧ c ∈ keccakVirtualColumns) ↔ (116 ≤ c ∧ c < 179) := by decide +kernel

/-- A placement has the column's size. -/
theorem place_size (h : Honest W) {c : Nat} {p : Placement} (hp : W.layout.placements.getD c none = some p) : c < 210 ∧ p.variableCount = kaps.getD c 0 := by
  rw [places_of h, placementsOf_getD, kaps_len] at hp
  split_ifs at hp with hc
  refine ⟨hc, ?_⟩
  unfold placementOf at hp
  split at hp
  · rw [← Option.some.inj hp]
  · split_ifs at hp
    rw [← Option.some.inj hp]

/-- **The columns with no placement are the virtual ones.** -/
theorem spare_iff (h : Honest W) {c : Nat} (hc : c < 210) : W.layout.placements.getD c none = none ↔ (116 ≤ c ∧ c < 179) := by
  rw [places_of h, placementsOf_getD, kaps_len, ite_eq_left hc, ← spare_kaps c hc]
  unfold placementOf
  split
  · rename_i s hs; simp [hs]
  · rename_i hs; simp [hs]

theorem rows_sizes : rows0.mem.size = 2 ^ 2 ∧ rows0.bc.size = 2 ^ 1 := rowsOf_sizes (powIndex 2) (κ := 2) sRun.memory 1 #[sStep]

theorem col_len (h : Honest W) {c : Nat} (hc : c < 210) : (W.cols.getD c #[]).size = 2 ^ kaps.getD c 0 := by
  have e := size_colsOf (κ := 2) (acc := rows0) (lb := 1) sRun.memory [0, 0, 0, 0, 0, 9] rows_sizes.1 rows_sizes.2 hc
  rw [h.cols, h.heights]
  refine e.trans ?_
  unfold kaps
  rw [columnKappas_getD _ _ _ _ hc]

theorem total_le : placedTotal kaps ≤ 51200 := by decide +kernel

theorem stack_arr (h : Honest W) : ∃ cols, W.stack = stackArray W.layout cols ∧ cols = W.cols := by
  have hW := h.witness
  unfold witness? at hW
  rw [ite_eq_left replay_small.boundary] at hW
  dsimp only at hW
  rw [show runSteps (powIndex sRun.logMemorySize) (powIndex sInput.prog.logSize) sInput.prog sRun = some #[sStep] from replay_small.replay] at hW
  dsimp only at hW
  split at hW
  · obtain ⟨L, -, rfl⟩ := Option.map_eq_some_iff.1 hW
    exact ⟨_, rfl, rfl⟩
  · exact absurd hW (by simp)

/-- **A placed column is in the stack at its placement.** -/
theorem placed_col (V : Vals W z ps sp q) {c : Nat} {p : Placement} (hp : W.layout.placements.getD c none = some p) :
    p.index + (W.cols.getD c #[]).size ≤ 51200 ∧ ∀ j < (W.cols.getD c #[]).size, q.getD (p.index + j) 0 = (W.cols.getD c #[]).getD j 0 := by
  have h := V.honest
  obtain ⟨hc, hk⟩ := place_size h hp
  obtain ⟨_, hs, rfl⟩ := stack_arr h
  have hm : rows0.mem.size = 2 ^ W.layout.logMemory := by rw [h.memory]; exact rows_sizes.1
  have hb : rows0.bc.size = 2 ^ W.layout.logBytecode := by rw [h.code.2]; exact rows_sizes.2
  obtain ⟨-, h1, h2, -, hP⟩ := ProverAsm.Model.Layout.buildLayout_some h.layout
  have hpl : W.layout.placements = (placementsOf (kappasOf W.layout)).1 := by rw [kappas_of h, places_of h]
  have hlog : W.layout.stackLog = (placementsOf (kappasOf W.layout)).2.1 := (layout_facts (acc := rows0) (κ := 2) (by rw [tabs_small]; exact h.layout)).2.2.2.2.2.1
  have key : ∀ (img : MemoryImage W.layout.logMemory), W.cols = colsOf img rows0 W.layout.tableLogHeights → _ := fun img e ↦
    And.intro e ((stackArray_colsOf rows0 W.layout hpl hlog hm hb img).2.1 c p hp)
  obtain ⟨img, e⟩ : ∃ img : MemoryImage W.layout.logMemory, W.cols = colsOf img rows0 W.layout.tableLogHeights := by rw [h.memory]; exact ⟨_, h.cols⟩
  obtain ⟨-, hv⟩ := key img e
  rw [← e, ← hs, kappas_of h, hk, ← col_len h hc] at hv
  obtain ⟨n, -, -, hq⟩ := V.cut
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have h0 : 0 < (W.cols.getD c #[]).size := by rw [col_len h hc]; exact Nat.two_pow_pos _
    have := (hv ((W.cols.getD c #[]).size - 1) (by omega)).1
    have := total_le
    omega
  · have := (hq (p.index + j)).symm.trans (hv j hj).2
    rwa [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD] at this

#guard_axioms placed_col
#guard_axioms spare_iff

end ProverAsm.Witness.CommitTwo
