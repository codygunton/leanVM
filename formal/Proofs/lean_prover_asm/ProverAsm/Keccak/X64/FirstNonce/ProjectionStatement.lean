module

public import ProverAsm.Keccak.X64.FirstNonce.Test

/-!
# `first_nonce`'s last two rounds and its test's words, the statement

`C202NonceProjection` is the step from the rounds' end to the test: the batch's first nonce is kept, and the four words
the test reads are the model's.
-/

namespace Deployment.C2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Model.Keccak ProverAsm.Statement.Keccak
open ProverX64V3Clmul

@[expose] public section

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

end

end Deployment.C2
