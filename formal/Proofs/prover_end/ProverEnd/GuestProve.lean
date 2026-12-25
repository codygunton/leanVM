module

public import ProverEnd.Machine
public import ProverEnd.GuestInput
public import Security.GuestCompleteness
import LeanVM.Guest.EndExecFinal

/-!
# The guest's proof, through `ProveCorrect`

On a node in the guest's relation and within the deployed limits, the guest's input built from the
specification's streams (`guestInput`: the guest program, its advice `guestAdvice` on the node, the
statement's digest, the rate) has an execution (`GuestExecutionComplete`, proved by
`guestExecution_complete_holds`), a valid input (`validInput_guestExecution`) and a valid
completeness choice at every rate in `1..=4` (the execution valid and within the cap, so no stack
premise). `guestProve_ok` composes them with `proveCorrect_bytes`:

* `Input.proof` is the guest's prover `guestProve` over Keccak-f[1600] in `Id` (`guestInput_proof`),
  the run of the specification's honest script `honestScriptOf` of that choice;
* `leanvm_prover_prove` stops at an allocation failure or returns, and status `OK` means the buffer
  holds those bytes;
* where the proof fits the buffer, the status is `OK` or `ALLOC_FAILED`.

The input is the one built from `guestStreams`: the honest pushes grouped by name, in the witness's
order, repeats included. The deployed host sorts and deduplicates the signatures before it builds
its streams; that its input is this one is checked empirically (`guest-diff`,
`Spec/Guest/Prover.lean`), not proved. What stays a premise: `ProveCorrect` itself (the machine
code's proof, on a host placing the pinned functions, `AllPlaced`), the entry's `EntryPre` (the caller's input layout, buffer, stack and
runtime), the node's relation and the deployed limits. Nothing here says the proof is accepted:
Keccak-f[1600] is a fixed permutation, and `modelCompleteness` bounds the random-permutation
experiment only.
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover LeanVM.Node

@[expose] public section

/-- The guest's input on the node `s`, `w` at the rate `rho`, built from the specification's
streams: the guest program, its advice `guestAdvice` on the node (the streams `guestStreams`, in the
witness's order), and the statement's digest under the guest's IV. -/
def guestInput (s : NodeStatement) (w : NodeWitness) (rho : Nat) : ProverAsm.Statement.Input :=
  ⟨Guest.guestProgram,
    Guest.guestAdvice (bytecodeWords Guest.guestProgram) (deployedIv Guest.guestProgram) s w,
    PublicInput.ofDigest (statementDigest (deployedIv Guest.guestProgram) s), rho⟩

/-- **The guest input's proof is the guest's prover**: `Input.proof` of `guestInput` is
`guestProve` over Keccak-f[1600] in `Id`. -/
theorem guestInput_proof (s : NodeStatement) (w : NodeWitness) (rho : Nat) :
    (guestInput s w rho).proof =
      Id.run (Guest.guestProve (m := Id) keccakF1600 Guest.guestProgram s w rho) := by
  unfold Guest.guestProve
  cases h : Guest.guestExecution Guest.guestProgram s w with
  | error e =>
    have hx : (guestInput s w rho).execution = .error e := h
    simp [ProverAsm.Statement.Input.proof, hx]
  | ok t => exact inputProof_eq_prove (x := guestInput s w rho) h

open NativeRustcX64 in
/-- **The guest's proof through `ProveCorrect`**: on a node in the guest's relation within the
deployed limits, at a rate in `1..=4`, the guest's input built from `guestStreams` has an execution
`t` whose choice is valid; its proof is `guestProve` over Keccak-f[1600] in `Id`, the run of the
choice's honest script; and `leanvm_prover_prove` stops at an allocation failure or returns where
status `OK` means the buffer holds `guestProve`'s bytes, and a proof that fits the buffer gives `OK`
or `ALLOC_FAILED`. -/
theorem guestProve_ok [Host] {stackSize : Nat}
    {s : NodeStatement} {w : NodeWitness}
    (hrel : NodeRelation (bytecodeWords Guest.guestProgram) (deployedIv Guest.guestProgram) s w)
    (hlim : Guest.DeployedLimits s w) {rho : Nat} (hρ : 1 ≤ rho ∧ rho ≤ 4)
    {own W : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {initState : MachineData}
    {retAddr : Int64} {post : MachineData → Prop}
    (hP : ProverAsm.Statement.ValidInput (guestInput s w rho) → (guestInput s w rho).rho < 2 ^ 32 →
      ProverAsm.Statement.Returns ProverAsm.Statement.proveLabel stackSize 1 own W buf cap initState
        retAddr post)
    (hpost : ∀ m, post m → ProverAsm.Statement.ProveOutcome (guestInput s w rho)
      (reg initState .rsi) buf cap m.dmem (ProverAsm.Statement.status m)) :
    ∃ t : Execution Guest.guestProgram,
      (guestInput s w rho).execution = .ok t ∧ (choiceOf (guestInput s w rho) t).Valid ∧
      (guestInput s w rho).proof =
        Id.run (Guest.guestProve (m := Id) keccakF1600 Guest.guestProgram s w rho) ∧
      Id.run (Guest.guestProve (m := Id) keccakF1600 Guest.guestProgram s w rho) =
        Id.run (runModel (m := Id) keccakF1600 Guest.guestProgram (guestInput s w rho).input
          (honestScriptOf (choiceOf (guestInput s w rho) t))) ∧
      ProverAsm.Statement.Returns ProverAsm.Statement.proveLabel stackSize 1 own W buf cap
        initState retAddr fun m ↦
          (ProverAsm.Statement.status m = 0 → ∃ bytes : Proof, BytesAt m.dmem buf bytes ∧
            some bytes =
              Id.run (Guest.guestProve (m := Id) keccakF1600 Guest.guestProgram s w rho)) ∧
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
  have hg := guestInput_proof s w rho
  refine ⟨t, hx, hc, hg, hg.symm.trans (inputProof_eq_honestRun hx hc),
    returns_mono (proveCorrect_bytes hP hpost hvalid hr) fun m hm ↦ ⟨fun h0 ↦ ?_, hm.2⟩⟩
  obtain ⟨_, bytes, -, -, hb, hp, -⟩ := hm.1 h0
  exact ⟨bytes, hb, hp.symm.trans hg⟩

end

end ProverEnd
