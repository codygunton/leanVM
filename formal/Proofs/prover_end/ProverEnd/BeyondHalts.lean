import ProverEnd.BeyondProof
import ProverAsm.Witness.CallerProgram
import ProverX64V3Clmul.Shim.ProgramOf
import LeanVM.Prover.ExecuteSound
import LeanVM.Prover.Witness
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf

namespace ProverFv.Drafts.C11Beyond

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Extraction LeanVM.Protocol LeanVM.Protocol.Verifier
open ProverAsm.Witness.EntryLoaded (wInput wProg) 
open ProverAsm.Witness.CallInput
open ProverAsm.Witness.CallerProgram (wProgram program_of spelled)

theorem mem_used (a b : E) : ∃ m, ((Exec.Mem.mk #[] #[] #[] #[] 2).put 0 a).bind (·.put 1 b) = .ok m ∧ m.used = 2 := ⟨_, rfl, rfl⟩

theorem executes_small : ∃ ex : Semantics.Execution wInput.prog, Exec.execute wInput.prog wInput.input wInput.adv = .ok ex ∧ ex.stepCount = 0 ∧ ex.logMemorySize = 1 := by
  obtain ⟨C, hC, hs⟩ := ctx_w
  obtain ⟨m, hm, hu⟩ := mem_used wInput.input.word0 wInput.input.word1
  unfold Exec.execute
  rw [hC]
  simp only [bind, Except.bind] at hm ⊢
  rw [ite_eq_right (show ¬ Exec.maxCells ≤ wInput.adv.mainFrame by decide)]
  simp only [pure, Except.pure]
  rw [show max wInput.adv.mainFrame 2 = 2 from rfl]
  simp only [hm, Except.mapError]
  rw [loop_end C _ _ ⟨by rw [hs], rfl⟩]
  refine ⟨_, rfl, rfl, ?_⟩
  show Nat.log2 m.used.nextPowerOfTwo = 1
  rw [hu]
  decide +kernel

/-- **`Halts` has an instance**: the program of one instruction. -/
theorem halts_instance : ∃ m y es t W, Halts wInput wProgram m y es t W := by
  obtain ⟨t, ht, h0, h1⟩ := executes_small
  have made : ProverX64V3Clmul.Shim.StartProgram wInput wProgram := (ProverX64V3Clmul.Shim.startProgram_iff valid_input).2 ⟨spelled, program_of⟩
  obtain ⟨m, y, es, hser, -⟩ := ProverX64V3Clmul.Execute.ExecOnce.serialRun_of_execute valid_input made ht
  have hc : t.committedSize ≤ 2 ^ 30 := by
    obtain ⟨κ, mem, n⟩ := t
    obtain rfl : n = 0 := h0
    obtain rfl : κ = 1 := h1
    simp [Execution.committedSize, Execution.opcodeCount, opcodeCountInRun, wInput, wProg, log2Ceil]
    decide
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 ((isSome_witness?_iff wInput.prog wInput.input t).2 ⟨Exec.execute_sound ht, hc⟩)
  exact ⟨m, y, es, t, W, valid_input, made, hser, ht, hW, rate_ok⟩

end ProverFv.Drafts.C11Beyond

#print axioms ProverFv.Drafts.C11Beyond.halts_instance
