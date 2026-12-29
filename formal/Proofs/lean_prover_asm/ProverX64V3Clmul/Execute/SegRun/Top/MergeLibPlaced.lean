module

public import ProverX64V3Clmul.Execute.SegRun.Top.MergeLibOf
public import ProverX64V3Clmul.Execute.WalkMem.HolesOfLib
import ProverAsm.Heavy

/-!
# The functions that the merge calls, in the program (x86-64)

`mergeLib_placed`: `MergeLib` from the contracts that `segments::run` takes and the placed code, the functions on the `Mem` too (`WalkMem/HolesOfLib.lean`). The largest
stack is `Mem::spread`'s, `S0 + 1008`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (MergePlaced)

/-- **The functions that the merge calls**, from the contracts that `segments::run` takes. -/
public theorem mergeLib_placed [Host] {rt : Runtime} {S0 S Si Sd off : Nat} {tb : BitVec 64} (hR : SegRunCalls rt S0 Si Sd tb off)
    (hS : S0 + 1008 ≤ S) (hp : MergePlaced) : MergeLib rt S :=
  have hc := hR.lib
  .of_calls hR (by have h : Args.argsFrame = 224 := rfl; omega) hp (memGrowHole_of_lib hp.mem hc (by omega)) (memLinkHole_of_lib hp.mem hc (by omega))
    (memConflictHole_of_lib hp.mem hc (by omega)) (memSpreadHole_of_lib hp.mem hc hS)

#guard_axioms mergeLib_placed

end ProverX64V3Clmul.Execute.SegRun.Top
