import ProverAsm.Transcript.X64Tier.AddScalar
import ProverAsm.Heavy

/-!
# C3.04: the landed statement as the target

No text was fixed in advance for C3.04. `Deployment.C3.Target.<name>` repeats the statement of the landed theorem of the
same name (`add_scalar_spec`), which proves it (`<name>_holds`).
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

/-- C3.04. The text was not fixed in advance: it repeats the landed statement.

Scalar observe and append under the required callee and reserve contracts.

The statement covers it: placed, and given `DuplexSpec` and `ReserveSpec`, `AddScalarSpec`. -/
def add_scalar_spec [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k → ∀ (rt : Runtime) (S : Nat),
    DuplexSpec → ReserveSpec rt S → AddScalarSpec rt S

/-- C3.04, by the landed `add_scalar_spec`. -/
theorem add_scalar_spec_holds [Host] : Deployment.C3.Target.add_scalar_spec :=
  fun _ hp rt S hD hR => ProverAsm.Transcript.X64Tier.AddScalar.add_scalar_spec hp rt S hD hR

#guard_axioms add_scalar_spec_holds

end Deployment.C3.Target
