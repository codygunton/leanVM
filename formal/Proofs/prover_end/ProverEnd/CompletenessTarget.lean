import ProverEnd.ExecutedModelTarget
import ProverEnd.ExecutedModelCheck
import ProverEnd.Choice
import ProverAsm.Model.Shim.Output
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverAsm.Heavy

/-!
# C11.09, the proof's bytes, and C11.12, the handoff to completeness

- **`FixedBytesAtCoreReturn`** (C11.09, bytes): the fixed model of `cpu::prove` gives what the end statement says of the input. **`fixedBytesAtCoreReturn_of`** proves it from three premises that are still open: `ExecutedModelIsProver` (C11.10), that the run of
  `execute_with` is one that its segments make, and that the layout's `mu` is the stack's size.
- **`ActualExecutionCompleteness`** (C11.12), **`actualExecutionCompleteness`**: a proof that Prove returns comes with a valid choice for the completeness experiment.

The examples at the end: an input and a run that meet the premises of `FixedBytesAtCoreReturn`; and a memory that meets those of `ActualExecutionCompleteness`, for each valid input of which the specification makes a proof.
**Not shown**: an input of which the specification makes a proof. No theorem computes one.
-/

namespace Deployment.C11.Target

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Extraction
open ProverAsm.Statement ProverAsm.Model ProverAsm.Model.End ProverAsm.Contract.Prove
open ProverX64V3Clmul.Shim (StartProgram)

/-- **C11.09, the bytes**: what the fixed model of `cpu::prove` (C11.10) gives for the run that `execute_with` returns is what the end statement says of the input, case by case (`ProveSpec`). In particular its bytes are `x.proof`.
That the machine's result is this model's is `cpu::prove`'s contract (`CpuProvePost`), not this text. -/
def FixedBytesAtCoreReturn : Prop :=
  ∀ (v : Free) (x : Input) (program : Shim.Program) (run : RunOut), ValidInput x → StartProgram x program →
    ((∃ m y es, SerialRun x program m y es ∧ run = haltRun program y es) ∨ ∃ e, RunFails x program e ∧ run.1 = .error e) →
    Shim.ProveSpec (fun e : Deployment.C11.Target.T.ExecError ↦ e.pc) (fun e ↦ e.fault) x
      (proveBytes (v.callees run) x.prog x.input program program.decoded.witness x.rho)

/-- **C11.12**: an outcome of Prove with status 0 gives a valid choice for the completeness experiment, and the bound holds for it over a random permutation. It speaks of the outcome of the end statement and of no run of the machine. -/
def ActualExecutionCompleteness : Prop :=
  ∀ (x : Input) (outp buf : BitVec 64) (cap : Nat) (d : DataMem), ValidInput x → ProveOutcome x outp buf cap d 0 →
    ∃ (t : Execution x.prog) (bytes : List UInt8),
      let c : CompletenessChoice := ⟨x.prog, x.input, t, x.rho⟩
      let adversary : CompletenessAdversary := pure c
      x.execution = .ok t ∧ ProverAsm.Model.End.StackFits x.prog t ∧ c.Valid ∧ x.proof = some bytes ∧
      OutputWritten d outp bytes.length 0 ∧ BytesAt d buf bytes ∧
      ∀ Q : Nat, adversary.QueryCostAtMost Rpm.permutationCallCost Q →
        Rpm.Pr (Rpm.run (completenessExperiment adversary)) (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤ completenessBound Q

/-! ## The proofs -/

/-- **`ActualExecutionCompleteness` holds**, with no premise. -/
theorem actualExecutionCompleteness : ActualExecutionCompleteness := by
  intro x outp buf cap d hv h
  rcases h with ⟨-, bytes, hp, hw, hb⟩ | ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩ | ⟨-, pc, h, -⟩
  · have hp0 := hp
    unfold Input.proof at hp
    split at hp
    case h_2 => cases hp
    rename_i t ht
    unfold LeanVM.Prover.prove at hp
    cases hW : witness? x.prog x.input t with
    | none => rw [hW] at hp; cases hp
    | some W =>
      rw [hW] at hp
      dsimp only at hp
      split at hp
      case isFalse => cases hp
      rename_i hρ
      obtain ⟨R, -, hw', -⟩ := ProverEnd.specSide (adv := x.adv) hv.1 ht
      have hfit : StackFits x.prog t := by
        intro steps hs
        rw [R.replay] at hs
        cases hs
        exact hw'.1 (by rw [hW]; rfl)
      refine ⟨t, bytes, ht, hfit, ProverEnd.validChoice_of_execute hv.1 ht hρ hfit, hp0, hw, hb, fun Q hQ ↦ ?_⟩
      exact completeness_of_vcv completeness_holds_vcv _ Q hQ
  all_goals first | omega | (have := h.1; omega)


section Bytes
open ProverAsm.Model.Orch ProverAsm.Model.OrchA ProverAsm.Model.ExecOrch
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.ExecOnce (serialExec)

/-- **C11.09's bytes, from three premises.**

- `h1`: the run that `execute_with` returns is one that the segments of its model make;
- `h4`: the model of `cpu::prove` is the specification's prover on the executions of the executor (C11.10);
- `h6`: the layout's `mu` is the logarithm of the stack's size (C7.01). -/
theorem fixedBytesAtCoreReturn_of
    (h1 : ∀ (v : Free) (x : Input) (program : Shim.Program) (run : RunOut), ValidInput x → StartProgram x program →
      ((∃ m y es, SerialRun x program m y es ∧ run = haltRun program y es) ∨ ∃ e, RunFails x program e ∧ run.1 = .error e) →
      ∃ threads, SegExecutesAs (v.callees run) GPow (onePlan program) threads program program.decoded.witness (x.input.word0, x.input.word1))
    (h4 : ExecutedModelIsProver)
    (h6 : ∀ (v : Free) (x : Input) (program : Shim.Program) m y es (t : Execution x.prog), ValidInput x → StartProgram x program → SerialRun x program m y es → x.execution = .ok t →
      ∃ steps, runSteps (powIndex t.logMemorySize) (powIndex x.prog.logSize) x.prog t = some steps ∧ MuIsStackLog (v.callees (haltRun program y es)) program (serialExec program y es) x.prog t steps) :
    FixedBytesAtCoreReturn := by
  intro v x program run hv made hrun
  obtain ⟨threads, hseg⟩ := h1 v x program run hv made hrun
  obtain ⟨hgood, henc, hwit, hmf, hctx, hexe⟩ := made.context hv
  have hnd : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
  obtain ⟨Cx, hC⟩ := Execute.ctxOf_ok Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, hS, hmf'⟩ := Execute.planNew_rel Execute.gInj hgood henc hnd hC
  have hx : ∀ {r}, Exec.execute x.prog x.input ((program.decoded.compiled program.decoded.hints).advice program.decoded.witness) = r → x.execution = r := fun h ↦ hexe.symm.trans h
  have key := proveBytes_spec (v.callees run) hv.1 hC hP hS hmf' hnd hseg x.rho (fun t he hρ W hW S stats hS ↦ by
      rcases hrun with ⟨m, y, es, hser, rfl⟩ | ⟨e, -, h⟩
      · obtain ⟨S', stats', h', hF⟩ := h4 v x program m y es t W ⟨hv, made, hser, hx he, hW, hρ⟩
        rw [h'] at hS
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj hS)
        exact hF (M := Id) keccakF1600
      · obtain ⟨exec, h2, -⟩ := prove_ok_fits hS
        exact absurd (h.symm.trans h2) (by simp)) (fun t he ↦ ProverEnd.replayFactsOf he) (fun t he exec h2 ↦ by
      rcases hrun with ⟨m, y, es, hser, rfl⟩ | ⟨e, -, h⟩
      · obtain ⟨steps, hs, hmu⟩ := h6 v x program m y es t hv made hser (hx he)
        obtain rfl := Except.ok.inj (show (.ok (serialExec program y es) : Except _ _) = .ok exec from h2)
        obtain rfl := Option.some.inj ((ProverEnd.replayFactsOf he).replay.symm.trans hs)
        exact hmu
      · exact absurd (h.symm.trans h2) (by simp))
  have hproof : specProof x.prog x.input ((program.decoded.compiled program.decoded.hints).advice program.decoded.witness) x.rho = x.proof := by
    unfold specProof Input.proof Input.execution
    rw [hexe]
    cases Exec.execute x.prog x.input x.adv <;> rfl
  have hexe' : Exec.execute x.prog x.input ((program.decoded.compiled program.decoded.hints).advice program.decoded.witness) = x.execution := hexe
  rw [hproof, hexe'] at key
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key
  exact ⟨k1, k2, k3, k4, k5, k6, k7⟩

end Bytes

/-! ## The premises hold together -/

/-- An input, its program and the executor's result meet the premises of `FixedBytesAtCoreReturn`. -/
example : ∃ (x : Input) (program : Shim.Program) (run : RunOut), ValidInput x ∧ StartProgram x program ∧
    ((∃ m y es, SerialRun x program m y es ∧ run = haltRun program y es) ∨ ∃ e, RunFails x program e ∧ run.1 = .error e) := by
  obtain ⟨m, y, es, _, _, h1, h2, h3, -⟩ := halts_instance
  exact ⟨_, _, _, h1, h2, .inl ⟨m, y, es, h3, rfl⟩⟩

/-- The bytes `l` in memory from the address 0. -/
private def atZero (l : List UInt8) : DataMem := ProverAsm.Runtime.writeBytes ∅ 0#64 (fun i ↦ l.getD i 0) l.length

/-- A part of them. -/
private theorem atZero_part {l u v w : List UInt8} (h : l = u ++ v ++ w) (hl : l.length ≤ 2 ^ 64) : BytesAt (atZero l) (BitVec.ofNat 64 u.length) v := fun i hi ↦ by
  have hlen : l.length = u.length + v.length + w.length := by rw [h]; simp [Nat.add_assoc]
  have e : (BitVec.ofNat 64 u.length + BitVec.ofNat 64 i - 0#64).toNat = u.length + i := by
    rw [BitVec.sub_zero, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [atZero, ProverAsm.Runtime.get?_writeBytes _ _ _ _ _ hl, e, ite_eq_left (by omega), h, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

/-- For each input of which the specification makes a proof of fewer than `2 ^ 63` bytes there is a memory with an outcome of status 0. -/
example (x : Input) (bytes : List UInt8) (h : x.proof = some bytes) (hl : bytes.length < 2 ^ 63) : ∃ (outp buf : BitVec 64) (cap : Nat) (d : DataMem), ProveOutcome x outp buf cap d 0 := by
  let a := leBytes 8 bytes.length
  let z := leBytes 8 0
  have ha : a.length = 8 := by simp [a, leBytes]
  have hz : z.length = 8 := by simp [z, leBytes]
  have hL : (a ++ z ++ bytes).length ≤ 2 ^ 64 := by simp only [List.length_append, ha, hz]; omega
  have p1 := atZero_part (u := []) (v := a) (w := z ++ bytes) (l := a ++ z ++ bytes) (by simp) hL
  have p2 := atZero_part (u := a) (v := z) (w := bytes) rfl hL
  have p3 := atZero_part (u := a ++ z) (v := bytes) (w := []) (l := a ++ z ++ bytes) (by simp) hL
  rw [ha] at p2
  rw [List.length_append, ha, hz] at p3
  exact ⟨-16#64, 16#64, bytes.length, atZero (a ++ z ++ bytes), .inl ⟨rfl, bytes, h, ⟨⟨by omega, p1, fun _ _ ↦ trivial⟩, ⟨by decide, p2, fun _ _ ↦ trivial⟩⟩, p3⟩⟩

end Deployment.C11.Target

#guard_axioms Deployment.C11.Target.actualExecutionCompleteness
#guard_axioms Deployment.C11.Target.fixedBytesAtCoreReturn_of
