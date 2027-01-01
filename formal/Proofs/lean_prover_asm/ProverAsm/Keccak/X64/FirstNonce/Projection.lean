module

public import ProverAsm.Keccak.X64.FirstNonce.ProjectionStatement
import ProverAsm.Heavy

/-!
# `first_nonce`'s last two rounds and its test's words

`nonceProjection`: `post_step_first` gives the test's facts and the first nonce, and these facts name all four lanes'
words (`TestF`), also those of the lanes past the range's stop.
-/

namespace Deployment.C2

open NativeRustcX64 ProverAsm.Keccak.X64.FirstNonce

public section

/-- **From the rounds' end to the test**, on the machine: `C202NonceProjection`. -/
theorem nonceProjection [Host] : C202NonceProjection := by
  intro k m0 g st hp hst hA
  refine (post_step_first (fun _ _ h => h.step1) hp hst hA).monoR fun _ ⟨g', hA', hf, _⟩ => ⟨g', hA', hf, fun lane => ?_⟩
  rw [← hf]
  exact (hA'.p.2.2 (by omega)).2.2.1 lane.val lane.isLt

end

#guard_axioms nonceProjection

end Deployment.C2
