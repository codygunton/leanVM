module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemCallees
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergeStages
import ProverX64V3Clmul.Runtime.ReserveAlloc
import ProverAsm.Heavy

/-!
# The second half of an output's merge in `segments::run`, from the C library's contracts (x86-64)

`mergeWrites_of_lib`: `mergeWrites` with the callees of its links and of its events given by the C library's contracts
(`LibSpecs`) at a stack `S0` of at most the kit's, and the callees' code in the program.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Execute.WalkMem

public section

/-- **The second half of an output's merge**: its links moved, its events replayed, its counts made serial, the run set
to its end, for a merge that does not fail. `C` has the callees of the first half. -/
theorem mergeWrites_of_lib [Host] {c : Ctx} {S0 k : Nat} (C : Callees c) (hp : MemFnsPlaced)
    (hd : Placed ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.code k) (hc : LibSpecs c.rt S0)
    (hS : S0 ≤ c.S) : MergeWrites c False := by
  obtain ⟨_, hrs⟩ := hp.u32Reserve
  obtain ⟨_, hf⟩ := hp.finishGrow
  have hw : walkFrame = 2688 := rfl
  exact @mergeWrites _ c False C (.of_lib hp hc hS C.table0) (.of_lib hd C.df hc hS)
    (linksRehash_of_lib hp hc (by omega))
    (ProverX64V3Clmul.Runtime.reserve_core_alloc hrs hf hc.malloc hc.realloc (S := c.S + walkFrame) (size := 4)
      (align := 4) (by omega) (by decide) (by decide) (by decide) (by decide))
    (hc.memcpy.up (by omega))

end

#guard_axioms mergeWrites_of_lib

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
