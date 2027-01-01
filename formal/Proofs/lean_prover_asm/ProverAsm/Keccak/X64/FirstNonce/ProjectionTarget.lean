import ProverAsm.Keccak.X64.Full.Permute
import ProverAsm.Keccak.X64.Permute
import ProverAsm.Keccak.X64.FirstNonce
import ProverAsm.Commit.X64.Keep.SinkCallees
import ProverAsm.Witness.X64.Linear.Spec
import ProverAsm.Runtime.X64.Drain.Steps
import Bridge.ProverAsm.Statement.TranscriptTier.Grind
import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen
import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateShim
import ProverAsm.Keccak.X64.FirstNonce.Projection
import ProverAsm.Heavy

/-!
# C2.02's fixed text against `nonceProjection`

`Deployment.C2.Target.C202NonceProjection` is the fixed text of C2.02, under its file's imports and opens. It is
`Deployment.C2.C202NonceProjection` by definition (`c202_eq`), so `nonceProjection` proves it.
-/

namespace Deployment.C2.Target
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Model.Keccak ProverAsm.Statement.Keccak
open ProverX64V3Clmul

/-- C2.02, `keccak256::lanes` and `Spec/Keccak.lean`: exact reuse for hashing is
`ProverAsm.Keccak.X64.Full.permute_spec` (`Keccak/X64/Full/Permute.lean`, all 25 lanes
for continuation) and `ProverAsm.Keccak.X64.permute_spec` (`Keccak/X64/Permute.lean`,
packet of four output words per state for the digest). Their `Placed`, register match,
column-parity and read-only round-constant premises come from the actual hash body.
For `first_nonce` the matching live exit is at `test 0`: each of the four SIMD lanes
has its own template/nonce computation, but the consumer uses only output word 3
and masks it, testing only `min (stop - first) 4` live cases. `StackOk` and `At2`
are the real scratch and input cut; `RoundF` inside `fact` binds all lanes after 22
rounds. Exact local walk: `ProverAsm.Keccak.X64.FirstNonce.post_step`, with consumption
by `test_step` in `FirstNonce/Test.lean`. -/
def C202NonceProjection [Host] : Prop :=
  open ProverAsm.Keccak.X64.FirstNonce in
  ∀ k (m0 : MachineData) (g : Nat → BitVec 64) (st : MachineState),
    Placed Keccak.LanesFirstNonce.code k → StackOk m0 firstNonceStack →
    At2 k m0 24 Out0 H0 post (fact m0 23) g st →
    Eventually (step1 Host.exe) (fun s => ∃ g',
      At2 k m0 24 Out0 H0 (test 0) (fact m0 24) g' s ∧
      firstOf g' = firstOf g ∧
      ∀ lane : Fin 4, g' (testG lane.val) = (tested m0 (firstOf g) lane.val).toBitVec) st

/-- The fixed text is the statement that `Deployment.C2.nonceProjection` proves. -/
theorem c202_eq [Host] : Deployment.C2.Target.C202NonceProjection = Deployment.C2.C202NonceProjection := rfl

/-- **From the rounds' end to the test**, in C2.02's fixed text. -/
theorem nonceProjection [Host] : Deployment.C2.Target.C202NonceProjection := Deployment.C2.nonceProjection

#guard_axioms c202_eq
#guard_axioms nonceProjection

end Deployment.C2.Target
