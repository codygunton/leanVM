import ProverAsm.Commit.X64.RunLayers.Driver.Spec
import ProverAsm.Heavy

/-!
# C4.03: the statement and the theorem that proves it

`Deployment.C4.Target.C403` is the statement of
`ProverAsm.Commit.X64.RunLayers.Driver.run_layers_runs` under its file's opens, so that theorem proves it (`c403`).
-/

namespace Deployment.C4.Target
open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-- **C4.03: `run_layers` meets its contract.**

**Premises.** The code of `run_layers`, of its three closures and of `twiddle` is placed; the contracts of the C library's memory functions with `Sm` bytes of stack (`MemSpecs rt Sm`); and `Sm + 1824 ≤ S`.

**Why the precondition (`RunLayersPre`) speaks of `memcpy`'s slot and of the stack arguments.** The pinned code calls `memcpy` through its GOT slot, and reads its stack arguments while it writes the buffer. So the slot is off the buffer
and the source (`GotAt`), the stack arguments do not wrap around and are apart from the buffer, and the fixed bytes of `rt`, which the C library reads, are in place (`DataRule`).

**The ends.** `run_layers` always returns (`Spec`). -/
def C403 [Host] : Prop :=
  ∀ {rt : Runtime} {k kO kQ kL kT S : Nat},
    Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k →
    Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code kO →
    Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code kQ →
    Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code kL →
    Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kT → ∀ {Sm : Nat}, MemSpecs rt Sm →
    Sm + 1824 ≤ S → ∀ a, Spec (Kraken.label! runLayersLabel) (RunLayersPre rt S a) (RunLayersPost S a)

/-- **`run_layers`' contract**, in the row's statement. -/
theorem c403 [Host] : Deployment.C4.Target.C403 :=
  fun hp hpO hpQ hpL hpT _ hM hS ↦ ProverAsm.Commit.X64.RunLayers.Driver.run_layers_runs hp hpO hpQ hpL hpT hM hS

#guard_axioms c403

end Deployment.C4.Target
