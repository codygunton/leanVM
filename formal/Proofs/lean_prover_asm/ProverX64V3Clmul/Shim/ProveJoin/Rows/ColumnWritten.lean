import ProverX64V3Clmul.Shim.ProveJoin.Rows.Values
import ProverAsm.Model.Witness.Columns.Equiv
import ProverAsm.Model.Witness.Columns.Values
import ProverAsm.Model.KeccakGkr.Stage.ProveRet
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
import ProverAsm.Heavy

/-!
# The committed column of a witness is one that the build writes

**`column_written`**: for each witness of the specification, `q_keccak` is the column that `write_committed` writes for the input states of the `KECCAK` table, one for each row. With no row it is the column of the padding, and the list of
inputs is empty. This is the clause `column` of `KeccakCall`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

/-- **The committed column is one that `write_committed` writes** for the `KECCAK` table's input states. -/
theorem column_written {x : ProverAsm.Statement.Input} {W : Witness} {t : Execution x.prog} (hW : witness? x.prog x.input t = some W) :
    ∃ inputs : Array KeccakState, inputs.size = keccakSteps W ∧ ProverAsm.Model.KeccakGkr.Witness.WrittenBy (ProverAsm.Model.KeccakGkr.Stage.packLog (keccakSteps W)) inputs (keccakColumn W) := by
  obtain ⟨rows, hrows, hcol⟩ : ∃ rows : Array (Array K), rows.size = keccakSteps W ∧ keccakColumn W = qkeccakColumn rows (W.layout.tableLogHeights.getD opKeccak 0) (midStates rows (W.layout.tableLogHeights.getD opKeccak 0)) := by
    unfold witness? at hW
    split_ifs at hW
    dsimp only at hW
    split at hW
    · rename_i steps _
      split_ifs at hW
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hW
      refine ⟨(rowsOf (LeanVM.Extraction.powIndex t.logMemorySize) t.memory x.prog.logSize steps).tabs.getD 5 #[], ?_, ?_⟩
      · show _ = ((rowsOf (LeanVM.Extraction.powIndex t.logMemorySize) t.memory x.prog.logSize steps).tabs.toList.map (·.size)).getD 5 0
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
        cases (rowsOf (LeanVM.Extraction.powIndex t.logMemorySize) t.memory x.prog.logSize steps).tabs[5]? <;> rfl
      · unfold keccakColumn
        simp only [buildWitness]
        unfold colsOf
        simp [columnAt, qkeccak, opKeccak]
    · cases hW
  obtain ⟨hP, hpk⟩ := ProverAsm.Model.KeccakGkr.Stage.packLog_spec (keccakSteps W)
  have hN : W.layout.tableLogHeights.getD opKeccak 0 = ProverAsm.Model.KeccakGkr.Stage.packLog (keccakSteps W) + 4 := (ProverAsm.Model.Orch.witness_keccak_nLog hW).trans hpk
  rw [hN] at hcol
  generalize ProverAsm.Model.KeccakGkr.Stage.packLog (keccakSteps W) = P at hP hcol
  have hvs : (⟨P + 4, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).Valid := ⟨by show 9 ≤ P + 4; omega, by show 0 < 12; decide, by show 12 ∣ 24; decide⟩
  have hsl : (⟨P + 4, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).slots = 50 := by
    unfold ProverAsm.Model.KeccakGkr.Witness.Shape.slots ProverAsm.Model.KeccakGkr.Witness.Shape.segments
    norm_num
  let inputs : Array KeccakState := Array.ofFn (n := rows.size) fun i ↦ inState rows i
  refine ⟨inputs, by simp [inputs, hrows], fun _ ↦ 0, 0, fun _ ↦ 0, fun i hlt ↦ ?_⟩
  have hpos : 0 < 2 ^ (P + 4) := Nat.two_pow_pos _
  have hx : i % 2 ^ (P + 4) < 2 ^ (P + 4) := Nat.mod_lt _ hpos
  have hk : i / 2 ^ (P + 4) < 50 := (Nat.div_lt_iff_lt_mul hpos).2 hlt
  have hdm : i / 2 ^ (P + 4) * 2 ^ (P + 4) + i % 2 ^ (P + 4) = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hA := ProverAsm.Model.Witness.Columns.stateSlotsAt_of_col inputs (2 ^ (P + 4)) 50 12 (ProverAsm.Model.KeccakGkr.Witness.writeCommitted ⟨P + 4, 12⟩ inputs (fun _ ↦ 0) 0 fun _ ↦ 0) rfl rfl
    (fun hs hx ↦ ProverAsm.Model.KeccakGkr.Witness.writeCommitted_col hvs _ _ _ (hsl.symm ▸ hs) hx) hx hk
  have hB := ProverAsm.Model.Witness.Columns.stateSlotsAt_eq rows (P + 4) inputs (by simp [inputs]) (fun y hy ↦ by simp [inputs, Array.getD_eq_getD_getElem?, hy]) hx hk
  rw [hdm] at hA hB
  rw [hcol, ← hB, ← hA]

#guard_axioms column_written

end ProverX64V3Clmul.Shim.ProveJoin.Rows
