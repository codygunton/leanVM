module

public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.GrowOneU32

/-!
# The copy of `grow_one` for `Vec<u32>` (x86-64)

`u32_abort`: `GrowOneAbortFor` for `lean_vm_core`'s `RawVec<u32>::grow_one`, from the contract of the `finish_grow` that
it calls.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne

public section

variable [Host] {k kf : Nat} {rt : ProverAsm.Runtime.Runtime} {S S0 Sf : Nat}

/-- `grow_one` for `u32` (`lean_vm_core`). -/
theorem u32_abort (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k) (hfg : FgSpec fgSym rt Sf 4)
    (hS : Sf + 48 ≤ S) : GrowOneAbortFor GrowOneU32.u32GrowOneSym 4 4 rt S :=
  grow_one_abort hp rfl (GrowOneU32.u32WE.trans (rfl : _ = some [callLeaf fgSym 4 (some 4) 16]))
    (GrowOneU32.u32WP.trans rfl) hfg hS (by decide) (by decide) (by decide) (by decide)

end

#guard_axioms u32_abort

end ProverX64V3Clmul.Runtime
