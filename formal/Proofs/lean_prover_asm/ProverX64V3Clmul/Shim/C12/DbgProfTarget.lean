import ProverX64V3Clmul.Shim.C12.DbgProfLookup
import ProverAsm.Heavy

/-!
# C12.16: the lookup of `DBG_PROF`

`dbgProfLookup` is the corrected text. It is `Deployment.C12.dbgProfLookup` by definition (`dbgProfLookup_eq`), so the landed theorem proves it (`dbgProfLookup_holds`).
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime

/-- **C12.16: `std::env::var`'s inner function finds no `DBG_PROF`**, where the C library's `getenv` does not find the name. That the variable is not set is the premise `dbgProfAbsentGetenv`; it speaks of no other name.

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text places one function, and the run also enters the code of std's wrapper of `getenv`, which was then any code. Its entry also lacks facts that the walk uses: that the key and the slots do not wrap around, and that the key, the lock and
the result are apart from the stack, the runtime and each other. So it can not be proved.

**Weaker**: the wrapper is placed (`k'`), and the entry has these facts (`EnvVarPre`, in `EnvVarDbgProfSpec`).

**Stronger**: the stack `S` can be any size of at least `512` bytes more than `getenv` takes; the first text fixed it at `512` more. -/
def dbgProfLookup [Host] (rt : Runtime) (S0 S k k' : Nat) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k' →
  Deployment.C12.dbgProfAbsentGetenv S0 → MemcpySpec S0 → S0 + 512 ≤ S → EnvVarDbgProfSpec rt S

theorem dbgProfLookup_eq : @Deployment.C12.Target.dbgProfLookup = @Deployment.C12.dbgProfLookup := rfl

theorem dbgProfLookup_holds [Host] (rt : Runtime) (S0 S k k' : Nat) : Deployment.C12.Target.dbgProfLookup rt S0 S k k' :=
  Deployment.C12.dbgProfLookup_holds rt S0 S k k'

end

#guard_axioms dbgProfLookup_eq
#guard_axioms dbgProfLookup_holds

end Deployment.C12.Target
