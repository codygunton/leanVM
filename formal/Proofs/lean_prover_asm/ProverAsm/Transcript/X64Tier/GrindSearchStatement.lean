module

public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir
public import Bridge.ProverAsm.Statement.TranscriptTier.Grind
public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Transcript.X64Tier.CalleesStop
public import Spec.Prover.Run

/-!
# The proof-of-work search of the WHIR prover, the statement (x86-64)

`C306GrindSearch` is about the two calls of `grind` in `recursive_prover_with_prepared_basis`: both reach the same
placed function, that function meets its contract, and the search that the contract names takes the least nonce that
passes.
-/

namespace Deployment.C3

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul

@[expose] public section

/-- The directive of a call of `grind`. -/
def grindCall : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.sub (.label grindSym) .after_current_instruction))))

/-- **The proof-of-work search of the WHIR prover.** On placed code and under the runtime's contracts:

- directives 3209 and 7697 of `recursive_prover_with_prepared_basis` call `grind`, and its label is the placed function;
- `grind` meets its contract `GrindSpec`, and for a proof shorter than `2^61` bytes its only stop is a failed allocation (`GrindAllocSpec`);
- on every sponge, the search of `GrindSpec` has the least nonce below `1024 * 512 * 64` that passes 17 bits, or none
  passes.

`StaticsGot` and the last premise are facts of the linked image. The statement does not say that a call site is in a
state of `GrindPre`. -/
def C306GrindSearch [Host] : Prop :=
  ∀ k kg kd kn kc kr kf rt S0 Sw S tb cell off,
    Placed Whir.WhirRecursiveProverWithPreparedBasis.code k →
    Placed Transcript.ProverStateGrind.code kg → Placed Transcript.FiatShamirStateDuplex.code kd →
    Placed Keccak.LanesFirstNonce.code kn → Placed Transcript.FiatShamirProverFiatShamirStateClosure0.code kc →
    Placed Runtime.ReserveFiatShamir.code kr → Placed Runtime.FinishGrowFiatShamir.code kf →
    RuntimeContracts rt S0 Sw tb cell off → S0 + 80 ≤ S → S ≤ Sw → grindClaimStack ≤ S →
    ProverAsm.Transcript.X64Tier.Grind.StaticsGot → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel) →
    (∀ i ∈ ([3209, 7697] : List Nat), Host.prog[k + i]? = some grindCall) ∧
    Kraken.label! grindSym = Host.addrOf kg ∧ ProverAsm.Transcript.X64Tier.Callees.GrindAllocSpec rt S tb cell off ∧
    ∀ sp : Sponge,
      let passes := fun n => powOk 17
        (Id.run (absorbNonce (m := Id) keccakF1600 sp (LeanVM.Prover.nonceOf n))).1
      match grindFound sp with
      | none => ∀ n < 1024 * 512 * 64, passes n = false
      | some x => ∃ n < 1024 * 512 * 64,
          x = LeanVM.Prover.nonceOf n ∧ passes n = true ∧ ∀ i < n, passes i = false

end

end Deployment.C3
