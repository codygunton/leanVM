module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.GrowOneCopies
import all ProverAsm.Runtime.X64.GrowOneU32

/-!
# The copies of `grow_one` that `Mem::grow` and `Mem::link` call (x86-64)

`cell_abort` (the page table), `u32_abort` (a cell's links): `GrowOneAbortFor`, from `malloc`'s and `realloc`'s
contracts and the `finish_grow` that both call.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne ProverAsm.Runtime.X64.GrowOneCopies

public section

variable [Host] {k kf : Nat} {rt : ProverAsm.Runtime.Runtime} {S S0 Sf : Nat}

/-- `grow_one` for `Box<[Cell; PAGE]>`. -/
theorem cell_abort (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hS : S0 + 128 ≤ S) : GrowOneAbortFor cellGrowOneSym 8 8 rt S :=
  grow_one_abort hp rfl (cellWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 8) 16])) (cellWP.trans rfl)
    (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (show S0 + 80 + 48 ≤ S by omega)
    (by decide) (by decide) (by decide) (by decide)

/-- `grow_one` for `u32` (`lean_vm_core`). -/
theorem u32_abort (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k) (hfg : FgSpec fgSym rt Sf 4)
    (hS : Sf + 48 ≤ S) : GrowOneAbortFor GrowOneU32.u32GrowOneSym 4 4 rt S :=
  grow_one_abort hp rfl (GrowOneU32.u32WE.trans (rfl : _ = some [callLeaf fgSym 4 (some 4) 16]))
    (GrowOneU32.u32WP.trans rfl) hfg hS (by decide) (by decide) (by decide) (by decide)

end

#guard_axioms cell_abort
#guard_axioms u32_abort

end ProverX64V3Clmul.Runtime
