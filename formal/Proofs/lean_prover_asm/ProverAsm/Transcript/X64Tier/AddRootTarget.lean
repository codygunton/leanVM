import ProverAsm.Transcript.X64Tier.AddRoot
import ProverAsm.Heavy

/-!
# C3.05: the landed statement as the target

No text was fixed in advance for C3.05. `Deployment.C3.Target.<name>` repeats the statement of the landed theorem of the
same name (`add_root_spec`), which proves it (`<name>_holds`).
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

/-- C3.05. The text was not fixed in advance: it repeats the landed statement.

Root transport under the stated code, duplex and growth conditions.

The statement covers it: placed, and given `DuplexSpec` and `ReserveSpec` (the growth), `AddRootSpec`. -/
def add_root_spec [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code k → ∀ (rt : Runtime) (S : Nat),
    DuplexSpec → ReserveSpec rt S → AddRootSpec rt S

/-- C3.05, by the landed `add_root_spec`. -/
theorem add_root_spec_holds [Host] : Deployment.C3.Target.add_root_spec :=
  fun _ hp rt S hD hR => ProverAsm.Transcript.X64Tier.AddRoot.add_root_spec hp rt S hD hR

#guard_axioms add_root_spec_holds

end Deployment.C3.Target
