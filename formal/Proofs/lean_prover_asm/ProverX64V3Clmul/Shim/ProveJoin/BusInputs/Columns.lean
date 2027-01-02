import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Run
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Live
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Args
import ProverAsm.Bus.X64.Balance.Runs.AtDrawn
import ProverAsm.Model.Witness.Columns.Targets
import ProverAsm.Heavy

/-!
# The slices of the columns are those of the witness

`col_word`: the stack has a placed column's words at its placement. `slice_placed`, `slice_virtual`: what the slice of a column is (`slicesV`). `placements_at`: the code's placements are those of the witness. `slices_cols`: each slice is its column's.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Witness.Columns
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (Placement Layout opKeccak qkeccak keccakSlot keccakVirtualColumns placementsOf)
open ProverAsm.Model.OrchA (StackCut)

section
variable {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} {W : Witness}

set_option maxRecDepth 4000 in
/-- The stack has a placed column's words, in order. -/
theorem col_word (hW : witness? prog input e = some W) {c : Nat} {p : Placement} (h : W.layout.placements.getD c none = some p) {j : Nat} (hj : j < 2 ^ p.variableCount) : W.stack.getD (p.index + j) 0 = (W.cols.getD c #[]).getD j 0 := by
  unfold witness? at hW
  split_ifs at hW
  rcases hrs : runSteps (LeanVM.Extraction.powIndex e.logMemorySize) (LeanVM.Extraction.powIndex prog.logSize) prog e with _ | steps
  · simp [hrs] at hW
  simp only [hrs] at hW
  split_ifs at hW
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hW
  obtain ⟨h1, h2, -, -, h5, h6, -⟩ := buildLayout_some hL
  obtain ⟨hmem, hbc⟩ := rowsOf_sizes (LeanVM.Extraction.powIndex e.logMemorySize) e.memory prog.logSize steps
  have key : ∀ (κ : Nat) (img : MemoryImage κ), L.logMemory = κ → ∀ acc : Rows, acc.mem.size = 2 ^ κ → acc.bc.size = 2 ^ L.logBytecode →
      (stackArray L (colsOf img acc L.tableLogHeights)).getD (p.index + j) 0 = ((colsOf img acc L.tableLogHeights).getD c #[]).getD j 0 := by
    rintro κ img rfl acc hm hb
    exact stack_colsOf L acc h5 h6 hm hb img h hj
  have hbc' : (rowsOf (LeanVM.Extraction.powIndex e.logMemorySize) e.memory prog.logSize steps).bc.size = 2 ^ L.logBytecode := by rw [hbc, logBytecode_eq hL]
  have := key _ e.memory h1 _ hmem hbc'
  unfold buildWitness
  exact this

/-- The heights of the columns, as the layout has them. -/
abbrev ksOf (W : Witness) : List Nat := kappasOf W.layout

/-- The place of `q_keccak`, and the height of the KECCAK table. -/
abbrev qkOf (W : Witness) : Nat := offOf (ksOf W) qkeccak
abbrev tauOf (W : Witness) : Nat := W.layout.tableLogHeights.getD 5 0

theorem placement_of (hW : witness? prog input e = some W) {c : Nat} (hc : c < 210) : W.layout.placements.getD c none = placementOf (ksOf W) ((ksOf W).getD c 0) c := by
  obtain ⟨-, -, -, -, h5, -⟩ := buildLayout_some (ProverAsm.Model.Orch.witness_buildLayout hW)
  rw [h5, placementsOf_getD, ite_eq_left (by rw [columnKappas_length]; exact hc)]

set_option linter.unusedSimpArgs false in
/-- A column is virtual where it has no placement. -/
theorem virtual_iff (hW : witness? prog input e = some W) {c : Nat} (hc : c < 210) : W.layout.placements.getD c none = none ↔ 116 ≤ c ∧ c < 179 := by
  rw [placement_of hW hc]
  unfold placementOf
  rw [keccakSlot_eq]
  have hv := mem_keccakVirtualColumns c
  split_ifs with h1 h2 h3 <;> simp only [reduceCtorEq, false_iff, true_iff, iff_true, iff_false, hv] at * <;> omega

theorem slotOf_eq (c : Nat) : slotOf c = keccakSlot c := by
  rw [keccakSlot_eq]
  unfold slotOf
  split_ifs <;> first | rfl | omega

/-- The code's placements: those of the columns with a place of their own. -/
theorem stacked_get (hW : witness? prog input e = some W) {c : Nat} (hc : c < 210) : (stackedPlacements W.layout).getD c none = if slotOf c = none then W.layout.placements.getD c none else none := by
  obtain ⟨-, -, -, -, h5, -⟩ := buildLayout_some (ProverAsm.Model.Orch.witness_buildLayout hW)
  rw [List.getD_eq_getElem?_getD, stackedPlacements_getElem? _ _ h5, ite_eq_left (by rw [columnKappas_length]; exact hc), Option.getD_some, placement_of hW hc, slotOf_eq]
  have hm := mem_blockColsOf (ksOf W) (c := c)
  unfold placementOf placedPair
  cases hs : keccakSlot c with
  | some s => rw [ite_eq_right (by rw [hm]; simp [hs])]; simp
  | none =>
    have hl : c < (ksOf W).length := by rw [columnKappas_length]; exact hc
    by_cases hv : c ∈ keccakVirtualColumns
    · rw [ite_eq_right (by rw [hm]; simp [hv])]; simp [hv]
    · rw [ite_eq_left (by rw [hm]; exact ⟨hl, hs, hv⟩)]; simp [hv]

theorem slot_place (hW : witness? prog input e = some W) {c s : Nat} (hc : c < 210) (hs : slotOf c = some s) : W.layout.placements.getD c none = some ⟨tauOf W, qkOf W + s * 2 ^ tauOf W⟩ := by
  rw [placement_of hW hc]
  rw [slotOf_eq] at hs
  have h1 : 73 ≤ c := by
    rw [keccakSlot_eq] at hs
    split_ifs at hs <;> omega
  unfold placementOf
  rw [hs]
  simp only
  rw [show (ksOf W).getD c 0 = tauOf W from (kappasOf_getD W.layout hc).trans (kappaAt_keccak _ h1 hc)]

theorem place_keccak (hW : witness? prog input e = some W) : W.layout.placements.getD 5 none = some ⟨tauOf W + 6, qkOf W⟩ := by
  rw [placement_of hW (by decide)]
  unfold placementOf
  rw [keccakSlot_eq, ite_eq_right (by decide), ite_eq_right (by decide)]
  simp only
  rw [ite_eq_right (by rw [mem_keccakVirtualColumns]; decide), kappasOf_getD W.layout (by decide)]
  rfl

/-- The numbers of the placements are in the stack. -/
theorem place_bounds (hW : witness? prog input e = some W) {n : Nat} (hn : n = W.layout.stackLanes * 2 ^ (W.layout.stackLog - 6)) :
    (∀ i < 210, ∀ p, (stackedPlacements W.layout).getD i none = some p → p.index + 2 ^ p.variableCount ≤ n) ∧ (∃ p, (stackedPlacements W.layout).getD 5 none = some p ∧ p.index = qkOf W) ∧ ∀ s < 64, qkOf W + s * 2 ^ tauOf W + 2 ^ tauOf W ≤ n := by
  subst hn
  refine ⟨fun i hi p hp ↦ ?_, ⟨_, by rw [stacked_get hW (by decide), ite_eq_left (by decide)]; exact place_keccak hW, rfl⟩, fun s hs ↦ ?_⟩
  · rw [stacked_get hW hi] at hp
    split_ifs at hp
    exact (BusTables.honest_placed hW hp).2
  · have h : qkOf W + 2 ^ (tauOf W + 6) ≤ _ := (BusTables.honest_placed hW (place_keccak hW)).2
    have : s * 2 ^ tauOf W + 2 ^ tauOf W ≤ 64 * 2 ^ tauOf W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hs
    rw [Nat.pow_add] at h
    omega

variable {q : BitVec 64} {bo bi : Nat → BitVec 64} {lo li : Nat → Nat}

/-- The slices, for the witness `W`. -/
abbrev sliceOf (W : Witness) (q : BitVec 64) (bo : Nat → BitVec 64) (lo : Nat → Nat) (bi : Nat → BitVec 64) (li : Nat → Nat) : Nat → BitVec 64 × Nat := slicesV (stackedPlacements W.layout) (qkOf W) (tauOf W) q bo lo bi li

theorem slice_placed (hW : witness? prog input e = some W) {c : Nat} (hc : c < 210) {p : Placement} (h : W.layout.placements.getD c none = some p) : sliceOf W q bo lo bi li c = (q + BitVec.ofNat 64 (8 * p.index), 2 ^ p.variableCount) := by
  have hv : ¬ (116 ≤ c ∧ c < 179) := fun hx ↦ by rw [(virtual_iff hW hc).mpr hx] at h; cases h
  unfold sliceOf slicesV withV
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold colV
  cases hs : slotOf c with
  | some s => rw [slot_place hW hc hs] at h; obtain rfl := Option.some.inj h; rfl
  | none => simp only; rw [stacked_get hW hc, ite_eq_left hs, h]

theorem slice_out {c : Nat} (h1 : 116 ≤ c) (h2 : c < 152) : sliceOf W q bo lo bi li c = (bo (c - 116), lo (c - 116)) := by
  unfold sliceOf slicesV withV
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem slice_in {c : Nat} (h1 : 152 ≤ c) (h2 : c < 179) : sliceOf W q bo lo bi li c = (bi (c - 152), li (c - 152)) := by
  unfold sliceOf slicesV withV
  rw [ite_eq_left (by omega)]

/-- A placed column's words are in the stack's buffer. -/
theorem placed_words (hW : witness? prog input e = some W) {stack : List K} {d : DataMem} (hS : StackCut stack.toArray W.stack W.layout.stackLog) (hl : stack.length = W.layout.stackLanes * 2 ^ (W.layout.stackLog - 6)) (hk : KsAt d q stack) {c : Nat} {p : Placement}
    (h : W.layout.placements.getD c none = some p) : ((W.cols.toList.map Array.toList).getD c []).length = 2 ^ p.variableCount ∧ KsAt d (q + BitVec.ofNat 64 (8 * p.index)) ((W.cols.toList.map Array.toList).getD c []) := by
  obtain ⟨h1, h2⟩ := BusTables.honest_placed hW h
  have e : (W.cols.toList.map Array.toList).getD c [] = (W.cols.getD c #[]).toList := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
    cases W.cols[c]? <;> rfl
  have hlen : (W.cols.getD c #[]).toList.length = 2 ^ p.variableCount := by rw [Array.length_toList]; exact h1
  have get : ∀ (A : Array K) {j : Nat} (hj : j < A.size), A.getD j 0 = A.toList[j]'(by rwa [Array.length_toList]) := fun A j hj ↦ by rw [Array.getElem_toList, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  have es : (W.cols.getD c #[]).toList = (stack.drop p.index).take (2 ^ p.variableCount) := by
    refine List.ext_getElem (by rw [hlen, List.length_take, List.length_drop]; omega) fun j hj _ ↦ ?_
    have hj' : j < 2 ^ p.variableCount := hlen ▸ hj
    obtain ⟨-, -, -, h4⟩ := hS
    have w := col_word hW h hj'
    rw [h4] at w
    have a1 : stack.toArray.getD (p.index + j) 0 = stack[p.index + j]'(by omega) := by simp [Array.getD_eq_getD_getElem?, show p.index + j < stack.length by omega]
    have a2 : (W.cols.getD c #[]).getD j 0 = (W.cols.getD c #[]).toList[j] := get _ (by rwa [Array.length_toList] at hj)
    rw [List.getElem_take, List.getElem_drop, ← a1, w, a2]
  rw [e]
  refine ⟨hlen, ?_⟩
  rw [es]
  exact ProverAsm.Bus.X64.Balance.CutState.ksAt_slice hk (by omega)

end

#guard_axioms col_word
#guard_axioms slice_placed
#guard_axioms placed_words
#guard_axioms place_bounds

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
