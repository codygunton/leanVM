import ProverAsm.Transcript.X64Tier.IntoProof
import ProverAsm.Heavy

/-!
# C3.08: `into_proof`'s contract with its stops

No text was fixed in advance for C3.08. `intoProof_allocIf` proves `Deployment.C3.Target.intoProof_spec`.
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

/-- C3.08. The text was not fixed in advance.

Conditional serialization body. The actual terminal caller still supplies IntoProofPre, its precondition.

`into_proof` returns as `IntoProofPost` says, or stops where `do_reserve_and_handle` stops. `q` is any condition under which the result, the proof and the openings, has less than `2^61` bytes. Under `q`
the stop is a failed allocation (`AllocStopIf`): `reserve_grow_spec` proves `ReserveStop q` for each `q` from the placed code and the C library. At `q = False` the premise is `ReserveSpec` and the
conclusion is `IntoProofSpec`. -/
def intoProof_spec [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Transcript.ProverStateIntoProof.code k → ∀ (rt : Runtime) (S : Nat) (q : Prop),
    ProverAsm.Runtime.X64.ReserveFs.ReserveStop q rt S → FreeSpec rt S → ∀ σ sponge proof openings h,
    (q → (proof ++ openings.reverse.flatten).length < 2 ^ 61) → SpecOrAllocIf q (Kraken.label! intoProofSym)
      (IntoProofPre rt S σ sponge proof openings h) (IntoProofPost rt S σ proof openings h)

/-- C3.08, by `intoProof_allocIf`. -/
theorem intoProof_spec_holds [Host] : Deployment.C3.Target.intoProof_spec :=
  fun _ hp _ _ _ hR hF => ProverAsm.Transcript.X64Tier.IntoProof.intoProof_allocIf hp hR hF

#guard_axioms intoProof_spec_holds

end Deployment.C3.Target
