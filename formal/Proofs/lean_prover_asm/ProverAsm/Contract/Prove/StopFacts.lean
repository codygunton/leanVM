module

public import ProverAsm.Contract.Prove.BuildRows
public import ProverAsm.Contract.Prove.RunOps
public import ProverAsm.Layout.X64.Build.Stops
import Common.Log2Ceil
import ProverAsm.Model.Orch.LayoutFacts
import ProverAsm.Heavy
import ProverAsm.Model.Witness.Columns.Equiv

/-!
# The build's panics are refuted for a run

`stopFacts_of_run`: the facts of the arguments that refute the build's panics (`Layout.X64.Build.StopFacts`), for a
run (`RunRows`) at the layout of its sizes, whose stack `layout_of` accepted (`mu ≤ MAX_STACKED_LOG`) and whose `span`
is below `2^60`.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Model.Witness.Columns (nStepsLog placementsOf_eq placementOf placedTotal committed_bounds)

public section

/-- **The stack of a layout that `layout_of` accepts** has at most `2^30` words. -/
theorem stack_le {logBc logMem : Nat} {rows : Vector Nat 6}
    (hmu : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu ≤ Whir.maxLogStack) :
    (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes *
      2 ^ ((ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu - 6) ≤ 2 ^ 30 := by
  obtain ⟨ks, h1, h2⟩ := layoutOf_shape logBc logMem rows
  rw [h1, h2]
  rw [h1] at hmu
  have hP := placedTotal_le_stackLog ks
  have hm : Whir.maxLogStack = 30 := rfl
  rw [placementsOf_eq] at hP hmu ⊢
  simp only at hP hmu ⊢
  have h16 : Whir.minLogStack ≤ max Whir.minLogStack (log2Ceil (placedTotal ks)) := Nat.le_max_left _ _
  have hmin : Whir.minLogStack = 16 := rfl
  obtain ⟨-, h2⟩ := committed_bounds (placedTotal ks) _ (by omega) hP
  rw [Nat.shiftLeft_eq] at h2
  exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- `log2Ceil` of the larger. -/
theorem log2Ceil_max (n k : Nat) : log2Ceil (if n < 2 ^ k then 2 ^ k else n) = max (log2Ceil n) k := by
  simp only [log2Ceil_eq_clog]
  split
  · rename_i h
    rw [Nat.clog_pow 2 k (by decide), Nat.max_eq_right]
    exact (Nat.clog_mono_right 2 (Nat.le_of_lt h)).trans (Nat.clog_pow 2 k (by decide)).le
  · rename_i h
    rw [Nat.max_eq_left]
    exact (Nat.clog_pow 2 k (by decide)).ge.trans (Nat.clog_mono_right 2 (Nat.le_of_not_lt h))

/-- **`taus[KECCAK]` is the rounded rows' log.** -/
theorem keccakTau_eq (logBc logMem : Nat) (rows : Vector Nat 6) :
    (ProverAsm.Model.Layout.layoutOf logBc logMem rows).taus.toList.getD opKeccak 0 =
      nStepsLog (rows.toList.getD opKeccak 0) := by
  unfold nStepsLog
  rw [log2Ceil_max, layoutOf_taus, List.getD_eq_getElem?_getD, Vector.toList_ofFn, List.getElem?_ofFn]
  simp only [show opKeccak < 6 by decide, dite_true, Option.getD_some]
  obtain ⟨⟨l⟩, hl⟩ := rows
  match l, hl with
  | [r0, r1, r2, r3, r4, r5], _ => simp [ProverAsm.Model.Layout.tableLogHeightsRs, tableLogFloors, opKeccak]

/-- **`q_keccak`'s column is placed**, `64` slots a row. -/
theorem qkeccak_placed (logBc logMem : Nat) (rows : Vector Nat 6) :
    ∃ p, (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements.getD qkeccak none = some p ∧
      p.variableCount = (ProverAsm.Model.Layout.layoutOf logBc logMem rows).taus.toList.getD opKeccak 0 + 6 := by
  obtain ⟨p, hp⟩ : ∃ p, (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements.getD qkeccak none = some p := by
    obtain ⟨hpl, -⟩ := layoutOf_placements logBc logMem rows
    rw [hpl, placementsOf_eq]
    have hlen : (layoutKappas logBc logMem rows).length = 210 := ProverAsm.Model.Orch.columnKappas_length _ _ _
    have h5 : (layoutKappas logBc logMem rows)[5]? = some ((layoutKappas logBc logMem rows)[5]'(by omega)) :=
      List.getElem?_eq_getElem _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, show qkeccak = 5 from rfl, h5,
      Option.map_some, Option.getD_some, Nat.zero_add]
    unfold placementOf
    rw [show keccakSlot 5 = none by decide]
    exact ⟨_, rfl⟩
  exact ⟨p, hp, (placed_vars hp).trans rfl⟩

/-- A column that is no `KECCAK` slot is placed, over its height. -/
theorem placed_at {logBc logMem : Nat} (rows : Vector Nat 6) {c v : Nat} (hc : c < 210) (hs : keccakSlot c = none)
    (hx : c ∉ keccakVirtualColumns)
    (hv : (layoutKappas logBc logMem rows).getD c 0 = v) :
    ∃ p, (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements.getD c none = some p ∧
      p.variableCount = v := by
  obtain ⟨p, hp⟩ : ∃ p, (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements.getD c none = some p := by
    obtain ⟨hpl, -⟩ := layoutOf_placements logBc logMem rows
    rw [hpl, placementsOf_eq]
    have hlen : (layoutKappas logBc logMem rows).length = 210 := ProverAsm.Model.Orch.columnKappas_length _ _ _
    have hk : (layoutKappas logBc logMem rows)[c]? = some ((layoutKappas logBc logMem rows)[c]'(by omega)) :=
      List.getElem?_eq_getElem _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, hk, Option.map_some,
      Option.getD_some, Nat.zero_add]
    unfold placementOf
    rw [hs]
    exact ⟨_, ite_eq_right hx⟩
  exact ⟨p, hp, (placed_vars hp).trans hv⟩

/-- **The memory's four columns are placed**, over the memory's height. -/
theorem memory_placed (logBc logMem : Nat) (rows : Vector Nat 6) {c : Nat} (hc : c < 4) :
    ∃ p, (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements.getD c none = some p ∧
      p.variableCount = logMem := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
  · exact placed_at rows (by decide) (by decide) (by decide) rfl
  · exact placed_at rows (by decide) (by decide) (by decide) rfl
  · exact placed_at rows (by decide) (by decide) (by decide) rfl
  · exact placed_at rows (by decide) (by decide) (by decide) rfl

variable {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}

/-- **The facts that refute the build's panics**, for a run at the layout of its sizes. -/
theorem stopFacts_of_run (h : RunRows prog img steps a)
    (hl : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps))
    (hmu : a.layout.shape.mu ≤ Whir.maxLogStack) (hspan : a.run.span < 2 ^ 60) : StopFacts a := by
  have hrows : a.blocks.size = (rowCounts prog img steps).toList.getD opKeccak 0 := by
    refine h.agrees.blocksSize.trans (h.agrees.keccakRows.trans ?_)
    simp [rowCounts, List.getD_eq_getElem?_getD, opKeccak]
  have hτ : a.layout.taus.toList.getD opKeccak 0 ≤ a.layout.shape.mu := by
    rw [hl]
    exact tau_le_mu _ _ _ (by decide)
  have hm : Whir.maxLogStack = 30 := rfl
  refine ⟨hspan, ⟨κ, h.agrees.memLen⟩, h.agrees.blocksSize, ?_, ?_, by omega, ?_, fun c hc ↦ ?_, opsFit_of_run h⟩
  · rw [hl] at hmu ⊢
    exact lt_of_le_of_lt (stack_le hmu) (by decide)
  · rw [hrows, hl]
    exact keccakTau_eq _ _ _
  · rw [hl]
    exact qkeccak_placed _ _ _
  · obtain ⟨p, hp, hv⟩ := memory_placed prog.logSize κ (rowCounts prog img steps) hc
    exact ⟨p, hl ▸ hp, by rw [hv]; exact h.agrees.memLen.symm⟩

end

#guard_axioms stopFacts_of_run

end ProverAsm.Contract.Prove
