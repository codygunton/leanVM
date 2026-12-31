import ProverAsm.Runtime.X64.Hrk.Entropy
import ProverAsm.Heavy

/-!
# C12.17: the call for random bytes

`entropyReturnFrame` is the corrected text; `entropy_returnsOrFails` proves it.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

/-- **C12.17: std's `hashmap_random_keys` returns any two words, or it stops because it got no random bytes** (`EntropyReturnsOrFails`). At its return memory changed only in the runtime's memory, on the stack below and in `hrkWrites`; the live blocks and the hole are
as before, and the statics are valid for the next call. The stop is at the calls of `panic_fmt` and `unwrap_failed` that report it (`AtEntropyFailure`).

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text places none of the functions that the run enters, gives one fixed final state for every run, and leaves out the end in which no random bytes come. So it can not be proved.

**Weaker**: six functions are placed; the contracts of the C library and the kernel for the five calls (`HrkLibc`) are premises; the bytes of `hrkWrites` are mapped at the entry; and the function may stop. The stop is known by its place alone; its cause is in C12.18.

**Stronger**: from the entry each run ends at the return or at the stop, and at the return the direction flag is clear and `OS_FUNCTIONS` is as it was or std's table (`OsStep`). -/
def entropyReturnFrame : Prop :=
  ∀ [Host] {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 : Nat} {e : BitVec 64} {k kn kd ko ki kc : Nat}, 832 + S0 ≤ S →
    NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k →
    NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn →
    NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd →
    NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko →
    NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki →
    NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc → HrkLibc R S0 e V →
    EntropyReturnsOrFails rt S

theorem entropyReturnFrame_holds : Deployment.C12.Target.entropyReturnFrame :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _} hS hp hpn hpd hpo hpi hpc hL ↦ entropy_returnsOrFails hS hp hpn hpd hpo hpi hpc hL

end

#guard_axioms entropyReturnFrame_holds

end Deployment.C12.Target
