import ProverX64V3Clmul.Shim.C12.DiagnosticTarget
import ProverX64V3Clmul.Shim.C12.EntropyTarget
import ProverAsm.Heavy

/-!
# C12.18: why random bytes or a message on `stderr` failed

`ioStopSource` joins the statements of C12.17 on the two calls.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

/-- **No example of a state at the entry of either call (`LeafPre` with `PathMaskAt`, `EprintPre`) is shown.** `Runtime.Witness.C12.ioStopSource_outer` shows the premises on the host and the library together.

**C12.18: a stop of the call for random bytes, or of the call that writes to `stderr`, comes after a failed request of the same execution.** These are the texts of C12.17 for the two calls, in each execution from the entry:

- `hashmap_random_keys` (`entropyReturnFrame`): at a stop, a failed `getrandom`, `open64` or `read` of this call stands before it (`EntropyAt`);
- `__eprint` (`diagnosticReturnFrame`): at the stop, a `write` to the descriptor `2` stands before it that failed, with an error other than `EINTR` and `EBADF`, or that wrote `0` bytes (`StderrAt`).

The other ends are the return, a request that has no return, and requests that are asked again for ever.

**The failed request is a place of this execution.** A trace of the program's own steps can not show it: the C library is outside the program, so such a trace stays at the entry of the call and never has its return (`not_observedGotReturn`).

**Premises**: the placed code and the contracts of the C library and the kernel, those of C12.17. The entry of the first call has the bytes of the path's constant (`PathMaskAt`). A `write` of `0` bytes is a cause of its own: std stops after it. -/
def ioStopSource : Prop :=
  (∀ [Host] (rt : Runtime) (S S0 : Nat) (e : BitVec 64) (V : Seen) (k kn kd ko ki kc : Nat), entropyReturnFrame rt S S0 e V k kn kd ko ki kc) ∧ diagnosticReturnFrame

theorem ioStopSource_holds : Deployment.C12.Target.ioStopSource := ⟨fun {_} ↦ entropyReturnFrame_holds, diagnosticReturnFrame_holds⟩

end

#guard_axioms ioStopSource_holds

end Deployment.C12.Target
