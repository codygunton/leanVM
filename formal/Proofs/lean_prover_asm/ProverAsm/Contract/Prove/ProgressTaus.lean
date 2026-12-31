module

public import ProverAsm.Layout.X64.Build.Shape
import ProverAsm.Heavy

/-!
# What `BuildPre` says of the tables' heights (x86-64)

The build's walk of the tables' fills takes `TausFit`: each of the six heights is below `64`. `BuildPre` bounds
`KECCAK`'s height (`ShiftsFit`) and the size of each placed column, and `TableVars` ties a height to the placed columns
of its table. So the height of a table with a placed column is bounded, and that of a table with none is not.

- `TablesPlaced`: each of the five other tables has a placed column.
- `tausFit_of_buildPre`: `TausFit` from `BuildPre` and `TablesPlaced`.
- `bareLayout_shape`: a layout with every clause of `BuildPre` on the layout's values alone, and not `TausFit`.
-/

namespace ProverAsm.Contract.Prove.Progress

open LeanVM.Protocol.Verifier NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Layout (LayoutRs)

@[expose] public section

/-- **Each table before `KECCAK` has a placed column.** -/
def TablesPlaced (L : LayoutRs) : Prop :=
  ∀ t < 5, ∃ i < tableWidths.getD t 0, ∃ p, L.placements.getD (globalColumnBases.getD t 0 + i) none = some p

/-- A layout with no placed column, whose first table has the height `64`. -/
def bareLayout : LayoutRs where
  push := []
  pull := []
  count := []
  placements := List.replicate ProverAsm.Model.Layout.Verifier.nColumnsRs none
  shape := ⟨6, 0⟩
  taus := #v[64, 0, 0, 0, 0, 9]
  rows := Vector.replicate 6 0

end

public section

/-- **The heights from the placed columns.** -/
theorem tausFit_of_placed {L : LayoutRs} (hs : ShiftsFit L) (hv : TableVars L) (hp : TablesPlaced L) : TausFit L := by
  intro t ht
  by_cases h5 : t = 5
  · subst h5
    exact hs.2.2.1
  · obtain ⟨i, hi, p, h⟩ := hp t (by omega)
    rw [← hv t ht i hi p h]
    exact hs.2.2.2 _ _ h

/-- **`TausFit` at the build's start**, from `BuildPre` and a placed column in each of the five tables. -/
theorem tausFit_of_buildPre [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {loc : BuildLoc} {a : BuildArgs} {m : MachineData}
    (h : BuildPre rt S σ T pool wp cell tb sc loc a m) (hp : TablesPlaced a.layout) : TausFit a.layout := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hs, hv, -⟩ := h
  exact tausFit_of_placed hs hv hp

theorem bareLayout_none (c : Nat) : bareLayout.placements.getD c none = none := by
  simp only [bareLayout, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem bareLayout_carve : CarveOk bareLayout := by
  have h : ProverAsm.Model.Witness.Columns.placedOrder bareLayout.placements = [] := by
    unfold ProverAsm.Model.Witness.Columns.placedOrder
    rw [List.filterMap_eq_nil_iff.2, List.mergeSort_nil]
    rintro ⟨p, i⟩ hx
    have hp := (List.mem_zipIdx' hx).2
    simp only [bareLayout, List.getElem_replicate] at hp
    subst hp
    rfl
  exact ⟨0, _, rfl, by rw [h]; rfl⟩

/-- **The clauses of `BuildPre` on the layout's values do not give `TausFit`**: `bareLayout` has them all, with
`RowsFitTaus` for arguments of at most one row a table. -/
theorem bareLayout_shape :
    bareLayout.placements.length = ProverAsm.Model.Layout.Verifier.nColumnsRs ∧
      (∀ c, 91 ≤ c → c < 116 → bareLayout.placements.getD c none = none) ∧
      ShiftsFit bareLayout ∧ TableVars bareLayout ∧ CarveOk bareLayout ∧
      keccakMinStepsLog ≤ bareLayout.taus.toList.getD opKeccak 0 ∧
      (∀ a : BuildArgs, a.layout = bareLayout → BytecodeWindowFits a) ∧
      (∀ a : BuildArgs, a.layout = bareLayout →
        (∀ t < 6, fillRows (ProverAsm.Model.Witness.Tables.tables.getD t .set) a.trace ≤ 1) → RowsFitTaus a) ∧
      ¬ TausFit bareLayout := by
  refine ⟨List.length_replicate, fun c _ _ ↦ bareLayout_none c, ⟨by decide, by decide, by decide, fun c p h ↦ ?_⟩,
    fun t _ i _ p h ↦ ?_, bareLayout_carve, by decide, fun a ha p h ↦ ?_, fun a _ h t ht ↦ ?_, fun h ↦ ?_⟩
  · rw [bareLayout_none] at h; cases h
  · rw [bareLayout_none] at h; cases h
  · rw [ha, bareLayout_none] at h; cases h
  · exact (h t ht).trans Nat.one_le_two_pow
  · exact absurd (h 0 (by decide)) (by decide)

end

#guard_axioms tausFit_of_buildPre
#guard_axioms bareLayout_shape

end ProverAsm.Contract.Prove.Progress
