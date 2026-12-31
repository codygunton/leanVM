import ProverAsm.Transcript.X64Tier.Duplex
import ProverAsm.Heavy

/-!
# C3.01: the landed statement as the target

No text was fixed in advance for C3.01. `Deployment.C3.Target.<name>` repeats the statement of the landed theorem of the
same name (`duplex_spec`), which proves it (`<name>_holds`).
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Statement.TranscriptTier

/-- C3.01. The text was not fixed in advance: it repeats the landed statement.

The placed transcript duplex body, not placement in the deployed ELF.

The statement covers it: placed anywhere, `duplex` meets `DuplexSpec`; placement is its premise. -/
def duplex_spec [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code k → DuplexSpec

/-- C3.01, by the landed `duplex_spec`. -/
theorem duplex_spec_holds [Host] : Deployment.C3.Target.duplex_spec :=
  fun _ hp => ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hp

#guard_axioms duplex_spec_holds

end Deployment.C3.Target
