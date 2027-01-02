import ProverX64V3Clmul.Runtime.Witness.Joint.ExecutionEntry
import ProverX64V3Clmul.Shim.ProveJoin.Rows.InputModel
import ProverAsm.Heavy

/-!
# The executor's run of the smallest input

`input0`: `InputModel` holds for the input `wInput` of one instruction, with the run `run0`. The specification's executor halts at once: the memory has the two words of the public input, and there is no step.
-/

namespace ProverAsm.Witness.States

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics LeanVM.Extraction
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End ProverAsm.Model.Orch
open ProverAsm.Witness.EntryLoaded (wInput wProg)
open ProverAsm.Witness.CallerProgram ProverAsm.Witness.EmptyRun ProverAsm.Witness.ExecutionEntry
open ProverX64V3Clmul.Shim (StartProgram)
open ProverX64V3Clmul.Shim.ProveJoin.Rows (InputModel)

/-- The execution. -/
def exec0 : Semantics.Execution wInput.prog := ⟨1, img0, 0⟩

theorem image0 {κ : Nat} (h : κ = 1) (f : MemoryImage κ) (hf : ∀ i : Fin (2 ^ κ), f i = 0) : (⟨κ, f⟩ : (κ : Nat) × MemoryImage κ) = ⟨1, img0⟩ := by
  subst h
  exact congrArg _ (funext hf)

theorem mem0 (a b : E) : ∃ m, ((Exec.Mem.mk #[] #[] #[] #[] 2).put 0 a).bind (·.put 1 b) = .ok m ∧ m.used = 2 ∧ m.peek 0 = a ∧ m.peek 1 = b := ⟨_, rfl, rfl, rfl, rfl⟩

/-- **The executor halts on the input with no step.** -/
theorem execution0 : wInput.execution = .ok exec0 := by
  obtain ⟨C, hC, hs⟩ := CallInput.ctx_w
  obtain ⟨m, hm, hu, p0, p1⟩ := mem0 wInput.input.word0 wInput.input.word1
  unfold ProverAsm.Statement.Input.execution Exec.execute
  rw [hC]
  simp only [bind, Except.bind] at hm ⊢
  rw [ite_eq_right (show ¬ Exec.maxCells ≤ wInput.adv.mainFrame by decide)]
  simp only [pure, Except.pure]
  rw [show max wInput.adv.mainFrame 2 = 2 from rfl]
  simp only [hm, Except.mapError]
  rw [CallInput.loop_end C _ _ ⟨by rw [hs], rfl⟩]
  have hi : m.image = ⟨1, img0⟩ := by
    have hk : Nat.log2 m.used.nextPowerOfTwo = 1 := by rw [hu]; decide +kernel
    refine image0 hk _ fun i ↦ ?_
    have h2 : i.val < 2 := Nat.lt_of_lt_of_eq i.isLt (congrArg (2 ^ ·) hk)
    show m.peek i.val = _
    generalize i.val = j at h2
    interval_cases j
    · exact p0.trans (by decide +kernel)
    · exact p1.trans (by decide +kernel)
  show (match m.image with | ⟨κ, img⟩ => (.ok ⟨κ, img, 0⟩ : Except (Nat × Exec.Fault) (Semantics.Execution wInput.prog))) = _
  rw [hi]
  rfl

/-- **The replay of the execution** has no step. -/
def replay0 : ReplayFacts wInput.prog wInput.input exec0 where
  steps := #[]
  boundary := by
    have h : minLogMem ≤ exec0.logMemorySize ∧ exec0.logMemorySize ≤ maxLogMem := by decide
    have h0 : (0 : E) = wInput.input.word0 := by decide +kernel
    have h1 : (0 : E) = wInput.input.word1 := by decide +kernel
    unfold LeanVM.Extraction.boundaryOK
    rw [dite_eq_left h]
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true h0, decide_eq_true h1⟩
  replay := by
    have h1 : Registers.initial = Registers.final wInput.prog := by decide +kernel
    have st : stepsFrom (LeanVM.Extraction.powIndex 1) (LeanVM.Extraction.powIndex 0) wInput.prog (Vector.ofFn wInput.prog.instructions) exec0.memory 0 Registers.initial #[] = some (#[], Registers.initial) := by
      unfold stepsFrom
      rfl
    unfold runSteps
    rw [show stepsFrom (LeanVM.Extraction.powIndex exec0.logMemorySize) (LeanVM.Extraction.powIndex wInput.prog.logSize) wInput.prog (Vector.ofFn wInput.prog.instructions) exec0.memory exec0.stepCount
      Registers.initial #[] = some (#[], Registers.initial) from st]
    exact ite_eq_left h1
  size := by decide
  rows := rfl

theorem parts0 : ReplayParts wInput.prog wInput.input wInput.adv exec0 replay0.steps := by
  intro C sm parts hC _ hp
  obtain ⟨C', hC', hs⟩ := CallInput.ctx_w
  obtain rfl : C' = C := Except.ok.inj (hC'.symm.trans hC)
  obtain ⟨n, hn⟩ : ∃ n, Exec.maxSteps = n + 1 := ⟨Exec.maxSteps - 1, by decide⟩
  rw [hn] at hp
  unfold ProverAsm.Model.Execute.loopParts at hp
  simp only [hs] at hp
  obtain rfl : [] = parts := Except.ok.inj hp
  exact .nil

/-- **`InputModel` holds for the smallest input.** -/
theorem input0 {Block : Type} {C : Callees (EntryTypes RunTrace Block)} (hC : ∀ p h i, C.executeWith p h i = (.ok (run0 Block), lanes0)) (ho : ∀ x p, OnceRuns C (oneRun (run0 Block) lanes0) x p) : InputModel C (oneRun (run0 Block) lanes0) wInput := by
  refine ⟨ho wInput, CallInput.valid_input, fun program e ks hp he _ ↦ ⟨exec0, execution0, replay0, parts0, ?_, (model0 hC ho).span program e ks hp he⟩⟩
  rw [hC] at he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  obtain rfl := Except.ok.inj h1
  obtain rfl := h2
  exact known0 hp

#guard_axioms execution0
#guard_axioms input0

end ProverAsm.Witness.States
