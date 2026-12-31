import ProverAsm.Witness.X64.Linear.Spec
import ProverAsm.Heavy

/-!
# C2.06: the landed statement as the target

No text was fixed in advance for C2.06. `Deployment.C2.Target.<name>` repeats the statement of the landed theorem of the
same name (`linear_spec`), which proves it (`<name>_holds`).
-/

namespace Deployment.C2.Target
open NativeRustcX64 ProverAsm.Statement.Keccak

/-- C2.06. The text was not fixed in advance: it repeats the landed statement.

The placed witness linear step, not the outer witness job or its runtime.

The statement covers it: placed anywhere, `positions::linear` meets `LinearSpec`; it says nothing of the outer job. -/
def linear_spec [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Keccak.WitnessXor.code k → LinearSpec

/-- C2.06, by the landed `linear_spec`. -/
theorem linear_spec_holds [Host] : Deployment.C2.Target.linear_spec :=
  fun _ hp => ProverAsm.Witness.X64.Linear.linear_spec hp

#guard_axioms linear_spec_holds

end Deployment.C2.Target
