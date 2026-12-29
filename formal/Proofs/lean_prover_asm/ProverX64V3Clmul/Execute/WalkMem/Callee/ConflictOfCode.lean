module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Conflict
public import ProverX64V3Clmul.Execute.ErrNew.OfCode
import ProverAsm.Heavy

/-!
# `Mem::conflict` from the placed code (x86-64)

`memConflict_of_code`: `memConflict_spec` with the contract of `ExecError::new` proved from its placed code.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Conflict

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`Mem::conflict` meets its contract**, with 656 bytes of stack more than the C library's functions take. -/
theorem memConflict_of_code [Host] {rt : Runtime} {S0 S k ke : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.MemConflict.code k)
    (he : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code ke) (hf : ProverAsm.Runtime.X64.Fmt.FmtPlaced)
    (hc : LibSpecs rt S0) (hS : S0 + 656 ≤ S) : MemConflictSpecIn rt S := by
  have h := memConflict_spec hp (ErrNew.execErrorNew_of_code he hf hc (S := S - 80) (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at h

end

#guard_axioms memConflict_of_code

end ProverX64V3Clmul.Execute.WalkMem.Conflict
