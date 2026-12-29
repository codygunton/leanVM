module

public import ProverAsm.Contract.Prove.RunRows
public import ProverAsm.Layout.X64.Build.Shape
import ProverAsm.Model.Orch.LayoutFacts
import ProverAsm.Model.Witness.Columns.Witness
import ProverAsm.Heavy
import Mathlib.Tactic.IntervalCases

/-!
# The build's conditions on the run, from the run's rows

`BuildPre` bounds what the build's code indexes: the counts below the powers that it tabulates, each table's rows within
the table's height, the bytecode counters within their column. `buildRows_of_run` gives these clauses for a run
(`RunRows`) at the layout of its sizes.

**Open.** `RunCounters`: the executor's bytecode counters are one for each instruction, and each is below `counts`.
`RunRows` does not say it: `RunAgrees` bounds them by the build's `span`, which may be more than `counts`. The writer is
the one of `RunRows`.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Model.Witness.Columns (placementsOf_eq placementOf)
open ProverAsm.Model.Witness.Tables (entriesOf)

@[expose] public section

/-- **The executor's bytecode counters**: one for each of the `2^logSize` instructions, each below `counts`. -/
structure RunCounters (logSize : Nat) (a : BuildArgs) : Prop where
  size : a.bytecodeCount.size = 2 ^ logSize
  below : BytecodeCountsBelow a

/-- **The build's clauses on the run and its layout.** -/
structure BuildRows (a : BuildArgs) : Prop where
  length : a.layout.placements.length = ProverAsm.Model.Layout.Verifier.nColumnsRs
  lanes : ∀ c, 91 ≤ c → c < 116 → a.layout.placements.getD c none = none
  vars : TableVars a.layout
  carve : CarveOk a.layout
  window : BytecodeWindowFits a
  counts : CountsBelowSpan a
  counters : BytecodeCountsBelow a
  rows : RowsFitTaus a
  keccak : keccakMinStepsLog ≤ a.layout.taus.toList.getD opKeccak 0

/-- **A placed column of `layoutOf`'s has its log-size.** -/
theorem placed_vars {logBc logMem : Nat} {rows : Vector Nat 6} {c : Nat} {p : Placement}
    (h : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements.getD c none = some p) :
    p.variableCount = (layoutKappas logBc logMem rows).getD c 0 := by
  obtain ⟨hpl, -⟩ := layoutOf_placements logBc logMem rows
  set ks := layoutKappas logBc logMem rows with hks
  rw [hpl, placementsOf_eq] at h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx] at h
  rcases hk : ks[c]? with _ | kc
  · simp [hk] at h
  · simp only [hk, Option.map_some, Option.getD_some, Nat.zero_add] at h
    rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
    split at h
    · cases h
    · unfold placementOf at h
      split at h
      · cases h; rfl
      · split at h
        · cases h
        · cases h; rfl

theorem layoutOf_length (logBc logMem : Nat) (rows : Vector Nat 6) :
    (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements.length =
      ProverAsm.Model.Layout.Verifier.nColumnsRs := by
  have h : (layoutKappas logBc logMem rows).length = 210 := ProverAsm.Model.Orch.columnKappas_length _ _ _
  rw [(layoutOf_placements logBc logMem rows).1, List.length_map, List.length_zipIdx, placementsOf_eq]
  simp only [List.length_map, List.length_zipIdx, h]
  decide +kernel

variable {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}

/-- **The recorded trace has the run's rows.** -/
theorem RunRows.fillRows_eq (h : RunRows prog img steps a) {t : Nat} (ht : t < 6) :
    fillRows (ProverAsm.Model.Witness.Tables.tables.getD t .set)
        a.trace = (rowCounts prog img steps).toList.getD t 0 := by
  have hR : (rowCounts prog img steps).toList.getD t 0 =
      ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD t #[]).size := by
    have e : (rowCounts prog img steps).toList.getD t 0 =
        ((rowsOf (powIndex κ) img prog.logSize steps).tabs.getD t #[]).size := by
      simp [rowCounts, List.getD_eq_getElem?_getD, ht]
    rw [e, ProverAsm.Model.Witness.Tables.rowsOf_tabs]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases (entriesOf (powIndex κ) img prog.logSize steps).tabs[t]? <;> simp
  obtain ⟨rs, htr, h0, h1, h2, h3, h4, h5⟩ := h.trace
  have g0 := h0.length_eq
  have g1 := h1.length_eq
  have g2 := h2.length_eq
  have g3 := h3.length_eq
  have g4 := h4.length_eq
  have g5 := h5.length_eq
  simp only [Array.length_toList] at g0 g1 g2 g3 g4 g5
  rw [hR, htr]
  have hs : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).toArray.size = l.length := fun f l ↦ by simp
  interval_cases t
  · exact (hs _ _).trans g0
  · exact (hs _ _).trans g1
  · exact (hs _ _).trans g2
  · exact (hs _ _).trans g3
  · exact (hs _ _).trans g4
  · exact (hs _ _).trans g5

/-- **The clauses for a run** at the layout of its sizes. -/
theorem buildRows_of_run (h : RunRows prog img steps a) (hc : RunCounters prog.logSize a)
    (hl : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps)) : BuildRows a where
  length := by rw [hl]; exact layoutOf_length _ _ _
  lanes c h1 h2 := by rw [hl]; exact ProverAsm.Model.Layout.layoutOf_keccakInputs_none _ _ _ h1 h2
  vars := by rw [hl]; exact tableVars_of_layoutOf _ _ _
  carve := by rw [hl]; exact carveOk_of_layoutOf _ _ _
  window p hp := by
    rw [hl] at hp
    rw [placed_vars hp, hc.size]
    exact Nat.le_refl _
  counts i hi := (h.agrees.memCount i (h.agrees.memLen ▸ hi)).1
  counters := hc.below
  rows := rowsFitTaus_of_layoutOf hl fun _ ht ↦ (h.fillRows_eq ht).le
  keccak := by rw [hl]; exact keccakTau_of_layoutOf _ _ _

end

#guard_axioms buildRows_of_run

end ProverAsm.Contract.Prove
