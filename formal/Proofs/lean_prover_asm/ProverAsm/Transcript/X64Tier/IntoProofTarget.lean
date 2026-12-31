import ProverAsm.Transcript.X64Tier.IntoProof
import ProverAsm.Heavy

/-!
# C3.08: the landed statement as the target

No text was fixed in advance for C3.08. `Deployment.C3.Target.<name>` repeats the statement of the landed theorem of the
same name (`intoProof_spec`), which proves it (`<name>_holds`).
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

/-- C3.08. The text was not fixed in advance: it repeats the landed statement.

Conditional serialization body. The actual terminal caller still supplies IntoProofPre.

The statement covers it: placed, and given `ReserveSpec` and `FreeSpec`, `IntoProofSpec`; `IntoProofPre` stays its
precondition. -/
def intoProof_spec [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Transcript.ProverStateIntoProof.code k → ∀ (rt : Runtime) (S : Nat),
    ReserveSpec rt S → FreeSpec rt S → IntoProofSpec rt S

/-- C3.08, by the landed `intoProof_spec`. -/
theorem intoProof_spec_holds [Host] : Deployment.C3.Target.intoProof_spec :=
  fun _ hp rt S hR hF => ProverAsm.Transcript.X64Tier.IntoProof.intoProof_spec hp rt S hR hF

#guard_axioms intoProof_spec_holds

end Deployment.C3.Target
