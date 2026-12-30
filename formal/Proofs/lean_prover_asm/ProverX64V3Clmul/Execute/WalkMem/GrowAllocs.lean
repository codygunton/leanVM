module

public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2
public import ProverX64V3Clmul.Runtime.GrowOneAborts
import all ProverAsm.Runtime.X64.GrowOneCopies
import ProverAsm.Heavy

/-!
# The growing `Vec`s of `walk::<Mem>` stop only on an allocation failure

The copies of `grow_one` that the walk calls for the step's row (`GrowOneAbortFor`): the rows' `Vec<Vec<Drow>>` and the `Vec<Lanes>`, from the
contract of the `finish_grow` that they call. `Runtime/GrowOneAborts.lean` has the page table's and the `Vec<u32>`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.GrowAllocs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne ProverX64V3Clmul.Runtime

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S Sf : Nat}

/-- `RawVec<Vec<Drow>>`. -/
theorem drowVec_alloc (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code k) (hfg : FgSpec fgSym rt Sf 24) (hS : Sf + 48 ≤ S) :
    GrowOneAbortFor GrowOneCopies.drowVecGrowOneSym 24 8 rt S :=
  grow_one_abort hp rfl (GrowOneCopies.drowVecWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 24) 16])) (GrowOneCopies.drowVecWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

/-- `RawVec<Lanes>`. -/
theorem lanes_alloc (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code k) (hfg : FgSpec fgSym rt Sf 200) (hS : Sf + 48 ≤ S) :
    GrowOneAbortFor GrowOneCopies.lanesGrowOneSym 200 8 rt S :=
  grow_one_abort hp rfl (GrowOneCopies.lanesWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 200) 16])) (GrowOneCopies.lanesWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

end

#guard_axioms drowVec_alloc
#guard_axioms lanes_alloc

end ProverX64V3Clmul.Execute.WalkMem.GrowAllocs
