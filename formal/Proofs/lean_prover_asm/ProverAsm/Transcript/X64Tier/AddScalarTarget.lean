import ProverAsm.Transcript.X64Tier.AddScalar
import ProverAsm.Heavy

/-!
# C3.04: `add_scalar`'s contract with its stops

No text was fixed in advance for C3.04. `add_scalar_allocIf` proves `Deployment.C3.Target.add_scalar_spec`.
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

/-- C3.04. The text was not fixed in advance.

Scalar observe and append under the required callee and reserve contracts.

`add_scalar` returns as `AddScalarPost` says, or stops where `do_reserve_and_handle` stops. `q` is any condition under which the proof has less than `2^61` bytes. Under `q` the stop is a failed
allocation (`AllocStopIf`): `reserve_grow_spec` proves `ReserveStop q` for each `q` from the placed code and the C library. At `q = False` the premise is `ReserveSpec` and the conclusion is `AddScalarSpec`. -/
def add_scalar_spec [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k → ∀ (rt : Runtime) (S : Nat) (q : Prop),
    DuplexSpec → ProverAsm.Runtime.X64.ReserveFs.ReserveStop q rt S → ∀ σ sponge proof openings h x,
    (q → proof.length < 2 ^ 61) → SpecOrAllocIf q (Kraken.label! addScalarSym)
      (AddScalarPre rt S σ sponge proof openings h x) (AddScalarPost rt S σ sponge proof openings h x)

/-- C3.04, by `add_scalar_allocIf`. -/
theorem add_scalar_spec_holds [Host] : Deployment.C3.Target.add_scalar_spec :=
  fun _ hp _ _ _ hD hR => ProverAsm.Transcript.X64Tier.AddScalar.add_scalar_allocIf hp hD hR

#guard_axioms add_scalar_spec_holds

end Deployment.C3.Target
