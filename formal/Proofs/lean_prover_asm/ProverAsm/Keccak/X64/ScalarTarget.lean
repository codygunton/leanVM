import ProverAsm.Keccak.X64.Scalar
import ProverAsm.Heavy

/-!
# C2.01: the landed statement as the target

No text was fixed in advance for C2.01. `Deployment.C2.Target.<name>` repeats the statement of the landed theorem of the
same name (`keccakF_correct`), which proves it (`<name>_holds`).
-/

namespace Deployment.C2.Target
open NativeRustcX64 ProverAsm.Statement.Keccak

/-- C2.01. The text was not fixed in advance: it repeats the landed statement.

Scalar Keccak permutation on the placed prover body under its frame and input conditions.

The statement covers it: placed anywhere, the body meets `KeccakFSpec`, whose pre and post state the frame and input
conditions and the permuted state. -/
def keccakF_correct [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k → KeccakFSpec

/-- C2.01, by the landed `keccakF_correct`. -/
theorem keccakF_correct_holds [Host] : Deployment.C2.Target.keccakF_correct :=
  fun _ hp => ProverAsm.Keccak.X64.Scalar.keccakF_correct hp

#guard_axioms keccakF_correct_holds

end Deployment.C2.Target
