import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.BuiltCols
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.WitnessOf
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.SidesModel
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Exec
import ProverAsm.Heavy

/-!
# The layout of the build and of the specification's witness

`layout_model`: the `Layout` that the build starts from is `layout_of`'s for the sizes of the specification's witness, with the witness's shape, places, heights, rows and sides; and the witness's number of Keccak rows is the trace's.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Extraction LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (ReplayFacts)

variable [Host] {cold : Option Nat} {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m : MachineData}

theorem layout_model (R : ReplayFacts prog input t) (F : WarmStartAt cold rt S σ tb off prog t.memory R.steps a T pool wp sc m) {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) (hr : W.rows = a.layout.rows.toList) :
    a.layout.shape = ⟨W.layout.stackLog, W.layout.stackLanes⟩ ∧
      (a.layout.placements = ProverAsm.Model.Witness.Columns.stackedPlacements W.layout ∧ a.layout.taus.toList = W.layout.tableLogHeights ∧ a.layout.rows.toList = W.rows) ∧
      ProverAsm.Contract.Bus.Balance.sidesOf W.layout = (a.layout.push.map ofLayoutBlock, a.layout.pull.map ofLayoutBlock, a.layout.count.map ofLayoutBlock) ∧
      W.rows.getD opKeccak 0 = a.trace.keccak.size := by
  have hL := ProverAsm.Model.OrchA.buildLayout_of_witness hW
  obtain ⟨-, hm, -⟩ := ProverAsm.Model.Layout.buildLayout_some hL
  have hb := (ProverAsm.Model.Bus.Balance.witness_layout hW).2
  have e0 : a.layout.rows = rowCounts prog t.memory R.steps := by rw [F.layout, layoutOf_rows]
  have hL2 := hL
  rw [hr] at hL2
  have e : a.layout = ProverAsm.Model.Layout.layoutOf W.layout.logBytecode t.logMemorySize a.layout.rows := by
    rw [hb, e0]
    exact F.layout
  obtain ⟨g1, -, -, -, g2, g3⟩ := ProverAsm.Model.Layout.layoutOf_eq hL2
  have g4 := sides_eq hL2
  dsimp only at g1 g2 g3 g4
  rw [← e] at g1 g2 g3 g4
  refine ⟨g3, ⟨g2, g1, hr.symm⟩, g4, ?_⟩
  have k := F.rows.agrees.keccakRows
  rw [hr, e0]
  refine Eq.trans ?_ k.symm
  unfold rowCounts
  rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList]
  rfl

omit [Host] in
/-- The specification's shape of a Keccak trace, in the words of the build's model. -/
theorem shape_model (n : Nat) : (ProverAsm.Model.Orch.shape n).nLog = ProverAsm.Model.Witness.Columns.nStepsLog n ∧ (ProverAsm.Model.Orch.shape n).depth = keccakDepth :=
  ⟨(ProverAsm.Model.Witness.Columns.nStepsLog_eq n).symm, rfl⟩

omit [Host] in
theorem col_list (cols : Array (Array K)) (i : Nat) : (cols.toList.map Array.toList).getD i [] = (cols.getD i #[]).toList := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  cases cols[i]? <;> rfl

omit [Host] in
/-- The public input's words as the code's slots have them. -/
theorem input_words (p : PublicInput) : ∀ s ∈ [(912, 0), (1336, 1), (128, 3), (904, 4)], ∃ w ∈ [(912, (publicInputDigest p)[0].toBitVec), (1336, (publicInputDigest p)[1].toBitVec), (128, (publicInputDigest p)[2].toBitVec), (904, (publicInputDigest p)[3].toBitVec)],
    w.1 = s.1 ∧ w.2.toNat = (ProverAsm.Statement.publicInputWords p).getD s.2 0 := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, rfl⟩

#guard_axioms layout_model

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
