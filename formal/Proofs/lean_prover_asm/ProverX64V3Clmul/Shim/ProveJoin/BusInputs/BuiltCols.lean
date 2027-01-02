import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Values
import ProverAsm.Contract.Prove.ReferenceStack
import ProverAsm.Model.Witness.Columns.Equiv
import ProverAsm.Heavy

/-!
# The unplaced columns of the built witness are the reference's

`words_of_build`: the built witness's `words` and `inputs` are the reference witness's columns `116` to `151` and `152` to `178`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove
open ProverAsm.Model.Witness.Columns

theorem words_of_columns {L : Layout} {cols : Array (Array K)} {w : StackWitness} (hpl : L.placements = (placementsOf (kappasOf L)).1) (hc : w.columns (StackLayout.ofLayout L) = cols)
    (hpos : ∀ c, 116 ≤ c → c < 179 → 0 < (cols.getD c #[]).size) (h1 : w.words.size ≤ 36) (h2 : w.inputs.size ≤ 27) :
    w.words.size = 36 ∧ w.inputs.size = 27 ∧ (∀ k < 36, w.words.getD k #[] = cols.getD (116 + k) #[]) ∧ ∀ k < 27, w.inputs.getD k #[] = cols.getD (152 + k) #[] := by
  have hklen : (kappasOf L).length = 210 := ProverAsm.Model.Witness.Columns.columnKappas_length _ _ _
  have hsplen : (stackedPlacements L).length = 210 := by simp [stackedPlacements, hpl, ProverAsm.Model.Witness.Columns.placementsOf_length, hklen]
  have key : ∀ c, 116 ≤ c → c < 179 → cols.getD c #[] = if 152 ≤ c ∧ c < 152 + w.inputs.size then w.inputs.getD (c - 152) #[] else if 116 ≤ c ∧ c < 116 + w.words.size then w.words.getD (c - 116) #[] else #[] := by
    intro c hc1 hc2
    have hz : (stackedPlacements L)[c]? = some none := by
      rw [stackedPlacements_getElem? (kappasOf L) L hpl, hklen, ite_eq_left (by omega), ite_eq_right (fun h ↦ absurd ((mem_blockColsOf_layout L c).1 h) (by omega))]
    have hs : qkeccakSlotOf c = none := (by decide +kernel : ∀ c : Fin 179, 116 ≤ c.val → qkeccakSlotOf c.val = none) ⟨c, hc2⟩ hc1
    rw [← hc]
    unfold StackWitness.columns
    dsimp only [StackLayout.ofLayout]
    rw [getD_fold_set_add w.inputs.size (keccakBase + keccakInw) w.inputs.size rfl (fun k ↦ w.inputs.getD k #[]) _ (by
          rw [size_fold_set_add w.words.size (keccakBase + keccakOut) (fun k ↦ w.words.getD k #[])]
          simp only [List.size_toArray, List.length_map, List.length_zipIdx, hsplen]
          rw [show keccakBase + keccakInw = 152 from rfl]; omega) c #[],
      getD_fold_set_add w.words.size (keccakBase + keccakOut) w.words.size rfl (fun k ↦ w.words.getD k #[]) _ (by
          simp only [List.size_toArray, List.length_map, List.length_zipIdx, hsplen]
          rw [show keccakBase + keccakOut = 116 from rfl]; omega) c #[],
      show keccakBase + keccakInw = 152 from rfl, show keccakBase + keccakOut = 116 from rfl]
    congr 1
    congr 1
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx, hz]
    simp [hs]
  have e1 : w.words.size = 36 := by
    by_contra hn
    have h := key (116 + w.words.size) (by omega) (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
    have := hpos (116 + w.words.size) (by omega) (by omega)
    rw [h] at this
    exact absurd this (by simp)
  have e2 : w.inputs.size = 27 := by
    by_contra hn
    have h := key (152 + w.inputs.size) (by omega) (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
    have := hpos (152 + w.inputs.size) (by omega) (by omega)
    rw [h] at this
    exact absurd this (by simp)
  refine ⟨e1, e2, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [key _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [key _ (by omega) (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- **The unplaced columns.** -/
theorem words_of_build {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {steps : Array Step} {a : BuildArgs} {W : LeanVM.Prover.Witness}
    (h : RunRows prog t.memory steps a) (hl : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize t.logMemorySize (rowCounts prog t.memory steps))
    (hr : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps) (hW : witness? prog input t = some W) {chunk : Nat} {w : StackWitness}
    (hc : 0 < chunk) (hb : build chunk a.fill a.run a.stackLayout = some w) (h1 : w.words.size ≤ 36) (h2 : w.inputs.size ≤ 27) :
    w.words.size = 36 ∧ w.inputs.size = 27 ∧ (∀ k < 36, w.words.getD k #[] = W.cols.getD (116 + k) #[]) ∧ ∀ k < 27, w.inputs.getD k #[] = W.cols.getD (152 + k) #[] := by
  have hcols := BusTables.honest_cols hW
  unfold witness? at hW
  split_ifs at hW
  simp only [hr] at hW
  split_ifs at hW
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hW
  obtain ⟨L', hL', hs, hbc⟩ := h.layout hl
  obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
  obtain ⟨g1, g2⟩ := rowsOf_sizes (powIndex t.logMemorySize) t.memory prog.logSize steps
  obtain ⟨w', hw, hc', -⟩ := build_eq t.memory _ _ L hL g1 (by rw [hbc]; exact g2) a.run h.agrees a.fill (h.fills hL hs) chunk hc
  rw [hs] at hb
  obtain rfl : w = w' := Option.some.inj (hb.symm.trans hw)
  obtain ⟨-, -, -, -, hpl, -⟩ := layout_facts hL
  dsimp only [buildWitness] at hcols ⊢
  refine words_of_columns hpl hc' (fun c c1 c2 ↦ ?_) h1 h2
  have hw5 : (LeanVM.Protocol.Verifier.tables.getD 5 default).width = 137 := by decide +kernel
  have := (hcols 5 (by omega)).2 (c - 73) (Nat.lt_of_lt_of_eq (by omega : c - 73 < 137) hw5.symm)
  have hb5 : LeanVM.Protocol.Verifier.globalColumnBases.getD 5 0 = 73 := by decide +kernel
  rw [hb5, Nat.add_sub_cancel' (by omega)] at this
  exact this ▸ Nat.two_pow_pos _

#guard_axioms words_of_build

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
