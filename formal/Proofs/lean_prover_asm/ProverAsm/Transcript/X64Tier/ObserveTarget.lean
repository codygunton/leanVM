import ProverAsm.Transcript.X64Tier.Observe
import ProverAsm.Heavy

/-!
# C3.03: the landed statement as the target

No text was fixed in advance for C3.03. `Deployment.C3.Target.<name>` repeats the statement of the landed theorem of the
same name (`observe_spec`), which proves it (`<name>_holds`).
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Statement.TranscriptTier

/-- C3.03. The text was not fixed in advance: it repeats the landed statement.

Conditional observe theorem. DuplexSpec is its supplied premise, not a resolved call site. Later sampling work is
separate.

The statement covers it: placed, and given `DuplexSpec`, `ObserveSpec`. -/
def observe_spec [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code k → DuplexSpec → ObserveSpec

/-- C3.03, by the landed `observe_spec`. -/
theorem observe_spec_holds [Host] : Deployment.C3.Target.observe_spec :=
  fun _ hp hD => ProverAsm.Transcript.X64Tier.Observe.observe_spec hp hD

#guard_axioms observe_spec_holds

end Deployment.C3.Target
