import ProverAsm.Transcript.X64Tier.AddRoot
import ProverAsm.Heavy

/-!
# C3.05: `add_root`'s contract with its stops

No text was fixed in advance for C3.05. `add_root_stop` proves `Deployment.C3.Target.add_root_spec`.
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

/-- C3.05. The text was not fixed in advance.

Root transport under the stated code, duplex and growth conditions.

`add_root` returns as `AddRootPost` says, or stops where `do_reserve_and_handle` stops. `q` is any condition under which the proof has less than `2^61` bytes. Under `q` the stop is a failed
allocation (`AllocStopIf`): `reserve_grow_spec` proves `ReserveStop q` for each `q` from the placed code and the C library. At `q = False` the premise is `ReserveSpec` and the conclusion is `AddRootSpec`. -/
def add_root_spec [Host] : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code k → ∀ (rt : Runtime) (S : Nat) (q : Prop),
    DuplexSpec → ProverAsm.Runtime.X64.ReserveFs.ReserveStop q rt S → ∀ σ sponge proof openings h root,
    (q → proof.length < 2 ^ 61) → SpecOrAllocIf q (Kraken.label! addRootSym)
      (AddRootPre rt S σ sponge proof openings h root) (AddRootPost rt S σ sponge proof openings h root)

/-- C3.05, by `add_root_stop`. -/
theorem add_root_spec_holds [Host] : Deployment.C3.Target.add_root_spec :=
  fun _ hp _ _ _ hD hR => ProverAsm.Transcript.X64Tier.AddRoot.add_root_stop hp hD hR

#guard_axioms add_root_spec_holds

end Deployment.C3.Target
