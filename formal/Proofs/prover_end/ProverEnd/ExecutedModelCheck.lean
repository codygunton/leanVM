import ProverEnd.ExecutedModelTarget
import ProverAsm.Witness.CallerProgram
import ProverX64V3Clmul.Shim.ProgramOf
import LeanVM.Prover.ExecuteSound
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import LeanVM.Protocol.OpenPruned
import LeanVM.Protocol.Compile.Prog

/-!
# C11.10: provers that do nothing do not meet the texts

A statement on the prover's model must fail for a prover that does nothing. Two such provers stand here: `noProver` gives no script, as a model that
always returns an error, and `emptyProver` gives the empty script. For each executed choice, neither is complete (`CompleteOnExecuted`), and neither
is the specification's prover (`ProverOnExecuted`). `executed_instance` shows that there is an executed choice: a program of one instruction.

The proof of the empty script is eight zeros, the announced sizes. The rate that it announces is `0`, which the verifier rejects.
-/

namespace Deployment.C11.Target

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Extraction LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open ProverAsm.Witness.EntryLoaded (wInput wProg)
open ProverAsm.Witness.CallInput
open ProverAsm.Witness.CallerProgram (wProgram program_of spelled)

/-- The prover that gives no script: a model that always returns an error. -/
def noProver : RunProver := fun _ _ ↦ none

/-- The prover with the empty script. -/
def emptyProver : RunProver := fun _ _ ↦ some (.ret ())

/-! ## A property of every value that a computation returns -/

section
variable {Q : Type} {A : Q → Type} {α β : Type}

/-- Every value that `c` can return has the property `p`. -/
def Always (p : α → Prop) : Rpm.Free Q A α → Prop
  | .pure a => p a
  | .query _ k => ∀ r, Always p (k r)

theorem Always.bind {p : α → Prop} {q : β → Prop} {c : Rpm.Free Q A α} {f : α → Rpm.Free Q A β} (hc : Always p c) (hf : ∀ a, p a → Always q (f a)) :
    Always q (c >>= f) := by
  induction c with
  | pure a => exact hf a hc
  | query x k ih => exact fun r ↦ ih r (hc r)

theorem always_true (c : Rpm.Free Q A α) : Always (fun _ ↦ True) c := by
  induction c with
  | pure a => trivial
  | query x k ih => exact ih

theorem Always.after {q : β → Prop} (c : Rpm.Free Q A α) {f : α → Rpm.Free Q A β} (hf : ∀ a, Always q (f a)) : Always q (c >>= f) :=
  (always_true c).bind fun a _ ↦ hf a

end

theorem pr_one {α : Type} {p : α → Prop} {c : Rpm.Coins α} (h : Always p c) : Rpm.Pr c p = 1 := by
  induction c with
  | pure a => rw [Rpm.Pr_pure, ite_eq_left (show p a from h)]
  | query n k ih =>
    rw [Rpm.Pr_query, List.sum_ofFn, Finset.sum_congr rfl fun i _ ↦ ih i (h i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    exact div_self (by positivity)

theorem always_run {α : Type} {p : α → Prop} {game : Rpm.Comp α} (h : Always p game) (E : Rpm.Edges) :
    Always (fun o : α × Rpm.Edges ↦ p o.1) ((game.interp Rpm.lazyPermutation).run E) := by
  induction game generalizing E with
  | pure a => exact h
  | query q k ih => exact Always.after (Rpm.lazyPermutation q E) fun o ↦ ih o.1 (h o.1) o.2

/-- An event that every path meets has the probability `1`. -/
theorem pr_run_one {α : Type} {p : α → Prop} {game : Rpm.Comp α} (h : Always p game) : Rpm.Pr (Rpm.run game) p = 1 :=
  pr_one ((always_run h []).bind fun _ ho ↦ ho)

/-! ## The empty script -/

/-- The verifier's program rejects when all the announced sizes are zero. -/
theorem sizes_zero (value : List K → List E → E → VerifierProgram Unit) (bytecode : List K) (publicInput : LeanVM.Protocol.Digest256) :
    ∃ k : List E → VerifierProgram Unit, verifyExecution value bytecode publicInput = (VerifierProgram.readScalars 8).bind k ∧
      k (List.replicate 8 0) = .fail := by
  refine ⟨_, by
    unfold verifyExecution readAnnouncedSizes
    exact LeanVM.Protocol.Compile.VerifierProgram.bind_assoc _ _ _, ?_⟩
  have h1 : (List.replicate 8 (0 : E)).all (fun value ↦ decide (value.limb 1 = 0 ∧ value.limb 2 = 0)) = true := by decide +kernel
  have h2 : ¬ (1 ≤ kToNat (((List.replicate 8 (0 : E)).getLastD 0).limb 0) ∧ kToNat (((List.replicate 8 (0 : E)).getLastD 0).limb 0) ≤ 4) := by
    decide +kernel
  simp only [bind, VerifierProgram.bind, VerifierProgram.require, h1, h2, ite_true, ite_false]

theorem read_succ (n : Nat) (k : List E → VerifierProgram Unit) :
    (VerifierProgram.readScalars (n + 1)).bind k = .read fun x ↦ (VerifierProgram.readScalars n).bind fun xs ↦ k (x :: xs) := by
  show VerifierProgram.read _ = _
  congr 1
  funext x
  exact LeanVM.Protocol.Compile.VerifierProgram.bind_assoc (VerifierProgram.readScalars n) (fun xs ↦ .ret (x :: xs)) k

/-- `n` scalars read from an empty script: the proof holds `n` zeros. -/
theorem runFrom_zeros (F : KeccakState → Rpm.Comp KeccakState) (n : Nat) (k : List E → VerifierProgram Unit) (hk : k (List.replicate n 0) = .fail)
    (S : Option (Script Unit)) (hS : S = none ∨ S = some (.ret ())) (sp : Sponge) (cs : List (Tree × Nat)) :
    Always (fun r ↦ r = some ((List.replicate n (0 : E)).flatMap E.toBytes)) (runFrom F ((VerifierProgram.readScalars n).bind k) S sp cs) := by
  induction n generalizing k S sp with
  | zero =>
    show Always _ (runFrom F (k []) S sp cs)
    rw [show k [] = .fail from hk]
    rfl
  | succ n ih =>
    have h0 : Script.msgOf S = 0 := by rcases hS with rfl | rfl <;> rfl
    have h1 : Script.afterSend S = none := by rcases hS with rfl | rfl <;> rfl
    have e : (VerifierProgram.readScalars (n + 1)).bind k = .read fun x ↦ (VerifierProgram.readScalars n).bind fun xs ↦ k (x :: xs) := by
      exact read_succ n k
    rw [e]
    refine Always.after _ fun sp' ↦ ?_
    rw [h0, h1]
    refine (ih (fun xs ↦ k (0 :: xs)) hk none (.inl rfl) sp').bind fun r hr ↦ ?_
    subst hr
    show some _ = some _
    rw [List.replicate_succ, List.flatMap_cons]

theorem absorb_ground (F : KeccakState → Rpm.Comp KeccakState) (sp : Sponge) (x : E) (tag : Nat) (hg : sp.ground = none) :
    Always (fun sp' ↦ sp'.ground = none) (absorb F sp x tag) := by
  unfold absorb
  dsimp only
  split
  · have hd : Always (fun sp' : Sponge ↦ sp'.ground = none) (duplex F sp) := Always.after _ fun _ ↦ hg
    exact hd.bind fun _ ha ↦ ha
  · exact hg

/-- The verifier rejects a proof of `n` zeros where its program does. -/
theorem run_zeros (F : KeccakState → Rpm.Comp KeccakState) (n : Nat) (k : List E → VerifierProgram Unit) (hk : k (List.replicate n 0) = .fail)
    (s : VerifierProgramState) (hs : s.proof = (List.replicate n (0 : E)).flatMap E.toBytes) (hg : s.sponge.ground = none) :
    Always (fun r : Option (Unit × VerifierProgramState) ↦ r = none) (Compile.run F ((VerifierProgram.readScalars n).bind k) s) := by
  induction n generalizing k s with
  | zero =>
    show Always _ (Compile.run F (k []) s)
    rw [show k [] = .fail from hk]
    rfl
  | succ n ih =>
    have ht : takeScalar s.proof = some (0, (List.replicate n (0 : E)).flatMap E.toBytes) := by
      rw [hs, List.replicate_succ, List.flatMap_cons]
      exact LeanVM.Protocol.Compile.takeScalar_toBytes_append 0 _
    rw [read_succ, Compile.run]
    simp only [ht, hg]
    exact (absorb_ground F s.sponge 0 dsObserve hg).bind fun sp' h ↦ ih (fun xs ↦ k (0 :: xs)) hk _ rfl h

theorem emptyProof_rejected (c : CompletenessChoice) :
    Always (fun b ↦ b = false) (proveAndVerify Rpm.queryPermutation c.program c.input
      (ProverEnd.runModel Rpm.queryPermutation c.program c.input (.ret ()))) := by
  obtain ⟨k, e, hk⟩ := sizes_zero computedBytecodeValue (bytecodeWords c.program) (publicInputDigest c.input)
  refine Always.bind (p := fun r ↦ r = some ((List.replicate 8 (0 : E)).flatMap E.toBytes)) ?_ fun r hr ↦ ?_
  · unfold ProverEnd.runModel runScript
    rw [e]
    exact Always.after _ fun s ↦ runFrom_zeros _ 8 k hk _ (.inr rfl) _ _
  · subst hr
    show Always _ (leanVmVerifier _ _ _ _)
    unfold leanVmVerifier verifyWith runProof
    rw [e]
    refine Always.after _ fun s ↦ (run_zeros _ 8 k hk _ rfl rfl).bind fun r hr ↦ ?_
    subst hr
    rfl

/-! ## Neither prover meets the texts -/

set_option exponentiation.threshold 600 in
theorem bound_zero : completenessBound 0 < 1 := by
  unfold completenessBound
  norm_num

/-- A prover whose proof of an executed choice is rejected on every path is not complete. -/
theorem not_complete {P : RunProver} {c : CompletenessChoice} (hc : Executed c)
    (h : ∀ r : ExecutedRun c, Always (fun b ↦ b = false) (proveAndVerify Rpm.queryPermutation c.program c.input
      (proofFrom Rpm.queryPermutation c (P c r)))) : ¬ CompleteOnExecuted P := fun hP ↦ by
  classical
  have h1 := hP (fun _ h ↦ h.some) (.pure c) 0 trivial
  rw [pr_run_one] at h1
  · exact absurd h1 (not_le.2 bound_zero)
  · show Always _ (executedExperiment P (fun _ h ↦ h.some) (.pure c))
    unfold executedExperiment
    refine Always.bind (p := fun x ↦ x = c) rfl fun x hx ↦ ?_
    subst hx
    rw [dite_eq_left hc]
    exact (h _).bind fun b hb ↦ ⟨hc, hb⟩

/-- **A model that always fails is not complete**, whenever there is an executed choice. -/
theorem noProver_not_complete {c : CompletenessChoice} (hc : Executed c) : ¬ CompleteOnExecuted noProver :=
  not_complete hc fun _ ↦ rfl

/-- **The empty script is not complete**, whenever there is an executed choice. -/
theorem emptyProver_not_complete {c : CompletenessChoice} (hc : Executed c) : ¬ CompleteOnExecuted emptyProver :=
  not_complete hc fun _ ↦ emptyProof_rejected c

/-- **A model that always fails does not meet `ExecutedModelIsProver`'s text.** -/
theorem noProver_not_prover {c : CompletenessChoice} (hc : Executed c) : ¬ ProverOnExecuted noProver := fun h ↦
  noProver_not_complete hc h.complete

/-- **The empty script does not meet `ExecutedModelIsProver`'s text.** -/
theorem emptyProver_not_prover {c : CompletenessChoice} (hc : Executed c) : ¬ ProverOnExecuted emptyProver := fun h ↦
  emptyProver_not_complete hc h.complete

/-! ## An executed choice -/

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

/-- **There is an executed choice.** So the two provers fail without a premise. -/
theorem executed_instance : ∃ c, Executed c := by
  obtain ⟨m, y, es, t, W, h⟩ := halts_instance
  exact ⟨⟨wInput.prog, wInput.input, t, wInput.rho⟩, ⟨⟨wInput.adv, wProgram, m, y, es, W, h⟩⟩⟩

theorem idle_provers_fail : (¬ CompleteOnExecuted noProver ∧ ¬ ProverOnExecuted noProver) ∧ ¬ CompleteOnExecuted emptyProver ∧ ¬ ProverOnExecuted emptyProver := by
  obtain ⟨c, hc⟩ := executed_instance
  exact ⟨⟨noProver_not_complete hc, noProver_not_prover hc⟩, emptyProver_not_complete hc, emptyProver_not_prover hc⟩

#guard_axioms idle_provers_fail

end Deployment.C11.Target
