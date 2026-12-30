module

public import ProverAsm.Layout.X64.Build.Shape
import ProverAsm.Model.Orch.LayoutFacts
import ProverAsm.Heavy

/-!
# `layoutOf` places a column of each table before `KECCAK`

`layoutOf_tablesPlaced`: the first column of each of the tables 0 to 4 has a placement, for all sizes: a table without rows has one too, of its floor's height.
-/

namespace ProverAsm.Layout.X64.Build

open LeanVM.Protocol.Verifier
open ProverAsm.Model.Witness.Columns (placementsOf_eq placementOf)

public section

/-- **Each table before `KECCAK` has a placed column** in a layout that `layoutOf` gives. -/
theorem layoutOf_tablesPlaced {L : ProverAsm.Model.Layout.LayoutRs} {logBc logMem : Nat} {rows : Vector Nat 6}
    (hL : L = ProverAsm.Model.Layout.layoutOf logBc logMem rows) :
    ∀ t < 5, ∃ i < tableWidths.getD t 0, ∃ p, L.placements.getD (globalColumnBases.getD t 0 + i) none = some p := by
  subst hL
  intro t ht
  have hi : 0 < tableWidths.getD t 0 := by interval_cases t <;> decide
  have hc : globalColumnBases.getD t 0 + 0 < 210 ∧ keccakSlot (globalColumnBases.getD t 0 + 0) = none ∧
      globalColumnBases.getD t 0 + 0 ∉ keccakVirtualColumns := by
    interval_cases t <;> decide
  refine ⟨0, hi, ?_⟩
  obtain ⟨hpl, -⟩ := layoutOf_placements logBc logMem rows
  have hlen : (layoutKappas logBc logMem rows).length = 210 := ProverAsm.Model.Orch.columnKappas_length _ _ _
  generalize globalColumnBases.getD t 0 + 0 = c at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hk : (layoutKappas logBc logMem rows)[c]? = some ((layoutKappas logBc logMem rows)[c]'(hlen ▸ h1)) :=
    List.getElem?_eq_getElem _
  rw [hpl, placementsOf_eq]
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipIdx, hk, placementOf, h2, h3]

end

#guard_axioms layoutOf_tablesPlaced

end ProverAsm.Layout.X64.Build
