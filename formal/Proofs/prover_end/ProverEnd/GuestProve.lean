module

public import ProverEnd.Machine
public import ProverEnd.GuestInput
public import Security.GuestCompleteness
import LeanVM.Guest.EndExecFinal

/-!
# The deployed guest's proof, through `ProveCorrect`

On a node in the guest's relation and within the deployed limits, the input the deployed prover is
given (`guestInput`: the guest program, its advice on the node, the statement's digest, the rate)
has an execution (`GuestExecutionComplete`, proved by `guestExecution_complete_holds`), a valid
input (`validInput_guestExecution`) and a valid completeness choice at every rate in `1..=4`
(the execution valid and within the cap, so no stack premise). `guestProve_ok` composes them with
`proveCorrect_bytes`:

* `Input.proof` is the run of the specification's honest script `honestScriptOf` of that choice
  over Keccak-f[1600] in `Id`;
* `leanvm_prover_prove` stops at an allocation failure or returns, and status `OK` means the buffer
  holds those bytes;
* where the proof fits the buffer, the status is `OK` or `ALLOC_FAILED`.

What stays a premise: `ProveCorrect` itself (the machine code's proof), `placed`, the entry's
`EntryPre` (the caller's input layout, buffer, stack and runtime), the node's relation and the
deployed limits. Nothing here says the proof is accepted: Keccak-f[1600] is a fixed permutation, and
`modelCompleteness` bounds the random-permutation experiment only.
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover LeanVM.Node

@[expose] public section

/-- The input the deployed prover is given on the node `s`, `w` at the rate `rho`: the guest
program, its advice on the node, and the statement's digest under the guest's IV. -/
def guestInput (s : NodeStatement) (w : NodeWitness) (rho : Nat) : ProverAsm.Statement.Input :=
  ⟨Guest.guestProgram,
    Guest.guestAdvice (bytecodeWords Guest.guestProgram) (deployedIv Guest.guestProgram) s w,
    PublicInput.ofDigest (statementDigest (deployedIv Guest.guestProgram) s), rho⟩

open NativeRustcX64 in
/-- **The deployed guest's proof through `ProveCorrect`**: on a node in the guest's relation within
the deployed limits, at a rate in `1..=4`, the guest's input has an execution `t` whose choice is
valid; `Input.proof` is the run of its honest script over Keccak-f[1600] in `Id`; and
`leanvm_prover_prove` stops at an allocation failure or returns where status `OK` means the buffer
holds those bytes, and a proof that fits the buffer gives `OK` or `ALLOC_FAILED`. -/
theorem guestProve_ok {placed : ∀ [Host], Prop} {S Sw frames : Nat}
    (hP : ProverAsm.Statement.ProveCorrect placed S Sw frames) [Host] (hpl : placed)
    {s : NodeStatement} {w : NodeWitness}
    (hrel : NodeRelation (bytecodeWords Guest.guestProgram) (deployedIv Guest.guestProgram) s w)
    (hlim : Guest.DeployedLimits s w) {rho : Nat} (hρ : 1 ≤ rho ∧ rho ≤ 4)
    {R own : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {initState : MachineData}
    {retAddr : Int64}
    (hpre : ProverAsm.Statement.EntryPre S Sw (S + frames) 1 (guestInput s w rho) R own buf cap
      initState retAddr) :
    ∃ t : Execution Guest.guestProgram,
      (guestInput s w rho).execution = .ok t ∧ (choiceOf (guestInput s w rho) t).Valid ∧
      (guestInput s w rho).proof = Id.run (runModel (m := Id) keccakF1600 Guest.guestProgram
        (guestInput s w rho).input (honestScriptOf (choiceOf (guestInput s w rho) t))) ∧
      ProverAsm.Statement.Returns ProverAsm.Statement.proveLabel (S + frames) 1 own buf cap
        initState retAddr fun m ↦
          (ProverAsm.Statement.status m = 0 → ∃ bytes : Proof, BytesAt m.dmem buf bytes ∧
            some bytes = Id.run (runModel (m := Id) keccakF1600 Guest.guestProgram
              (guestInput s w rho).input (honestScriptOf (choiceOf (guestInput s w rho) t)))) ∧
          ∀ bytes : Proof, (guestInput s w rho).proof = some bytes → bytes.length ≤ cap →
            ProverAsm.Statement.status m = 0 ∨ ProverAsm.Statement.status m = 4 := by
  obtain ⟨t, he, hv, hcap⟩ := Guest.EndExec.guestExecution_complete_holds s w hrel hlim
  have hx : (guestInput s w rho).execution = .ok t := he
  have hc : (choiceOf (guestInput s w rho) t).Valid := ⟨hv, hcap, hρ⟩
  have hvalid : ProverAsm.Statement.ValidInput (guestInput s w rho) :=
    GuestInput.validInput_guestExecution he
  have hr : (guestInput s w rho).rho < 2 ^ 32 := by
    show rho < 2 ^ 32
    omega
  refine ⟨t, hx, hc, inputProof_eq_honestRun hx hc,
    returns_mono (proveCorrect_bytes hP hpl hvalid hr hpre) fun m hm ↦ ⟨fun h0 ↦ ?_, hm.2⟩⟩
  obtain ⟨t', bytes, he', -, hb, hp, -⟩ := hm.1 h0
  rw [hx] at he'
  cases he'
  exact ⟨bytes, hb, hp.symm.trans (inputProof_eq_honestRun hx hc)⟩

end

end ProverEnd
