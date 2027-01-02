module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.LibSpecs
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Runtime.X64.GrowOneAllocCopies
import all ProverAsm.Runtime.X64.GrowOneAllocCopies
import ProverX64V3Clmul.Hints.ReservePcs
import ProverAsm.Heavy

/-!
# The two copies of `grow_one` that the opening calls

`range_grow`, `ring_grow`: the contracts of `RawVec<Range<usize>>::grow_one` and `RawVec<Ring>::grow_one`, from their code, the code of `pcs`'s `finish_grow` and the C library's contracts.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne ProverAsm.Runtime.X64.GrowOneCopies
open ProverX64V3Clmul ProverX64V3Clmul.Runtime ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute

public section

variable [Host] {rt : Runtime} {S0 S k kf : Nat}

/-- **`RawVec<Range<usize>>::grow_one`.** -/
theorem range_grow (hp : NativeRustcX64.Placed Std.RawVecGrowOne3.code k) (hf : NativeRustcX64.Placed Std.RawVecInnerFinishGrow.code kf) (hL : LibSpecs rt S0) (hS : S0 + 128 ≤ S) :
    GrowOneAbortFor Std.RawVecGrowOne3.entryLabel 16 8 rt S :=
  grow_one_abort hp rfl (rangeWE.trans (rfl : _ = some [callLeaf pcsFgSym 8 (some 16) 16])) (rangeWP.trans rfl) (finish_grow_pcs hf hL) (by omega) (by decide) (by decide) (by decide) (by decide)

/-- **`RawVec<Ring>::grow_one`.** -/
theorem ring_grow (hp : NativeRustcX64.Placed Whir.BasisRingGrowOne.code k) (hf : NativeRustcX64.Placed Std.RawVecInnerFinishGrow.code kf) (hL : LibSpecs rt S0) (hS : S0 + 128 ≤ S) :
    GrowOneAbortFor Whir.BasisRingGrowOne.entryLabel 120 8 rt S :=
  grow_one_abort hp rfl (ringWE.trans (rfl : _ = some [callLeaf pcsFgSym 8 (some 120) 16])) (ringWP.trans rfl) (finish_grow_pcs hf hL) (by omega) (by decide) (by decide) (by decide) (by decide)

end

#guard_axioms range_grow
#guard_axioms ring_grow

end ProverAsm.Whir.Open
