import ProverAsm.Keccak.X64.FirstNonce
import ProverAsm.Heavy

/-!
# C2.05: the landed statement as the target

No text was fixed in advance for C2.05. `Deployment.C2.Target.<name>` repeats the statement of the landed theorem of the
same name (`firstNonce_correct`), which proves it (`<name>_holds`).
-/

namespace Deployment.C2.Target
open NativeRustcX64 ProverAsm.Statement.Keccak

/-- C2.05. The text was not fixed in advance: it repeats the landed statement.

Finds the least passing nonce in its admitted interval, or none. The grind caller supplies its interval and runtime
facts.

The statement covers it: placed anywhere, `first_nonce` meets `FirstNonceSpec`, whose post is the least passing nonce of
the interval or none. -/
def firstNonce_correct [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k → FirstNonceSpec

/-- C2.05, by the landed `firstNonce_correct`. -/
theorem firstNonce_correct_holds [Host] : Deployment.C2.Target.firstNonce_correct :=
  fun _ hp => ProverAsm.Keccak.X64.FirstNonce.firstNonce_correct hp

#guard_axioms firstNonce_correct_holds

end Deployment.C2.Target
