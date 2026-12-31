module

public import ProverX64V3Clmul.Execute.SegRun.Top.MergeLibOf
public import ProverX64V3Clmul.Execute.WalkMem.HolesOfLib
import ProverAsm.Heavy

/-!
# The functions that the merge calls, in the program (x86-64)

`mergeLib_placed`: `MergeLib` from the runtime's contracts and the placed code, the functions on the `Mem` too (`WalkMem/HolesOfLib.lean`). The largest
stack is `Mem::spread`'s, `S0 + 1008`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (MergePlaced)

/-- **The functions that the merge calls**, from the runtime's contracts. -/
public theorem mergeLib_placed [Host] {rt : Runtime} {S0 S Sw off : Nat} {tb cell : BitVec 64} (hR : RuntimeContracts rt S0 Sw tb cell off)
    (hS : S0 + 1008 ≤ S) (hp : MergePlaced) (hdk : BcmpSpecDf S0) : MergeLib rt S :=
  have hc := LibSpecs.of_contracts hR
  .of_contracts hR (by have h : Args.argsFrame = 224 := rfl; omega) hp hdk (memGrowHole_of_lib hp.mem hc (by omega)) (memLinkHole_of_lib hp.mem hc (by omega))
    (memConflictHole_of_lib hp.mem hc (by omega)) (memSpreadHole_of_lib hp.mem hc hS)

#guard_axioms mergeLib_placed

end ProverX64V3Clmul.Execute.SegRun.Top
