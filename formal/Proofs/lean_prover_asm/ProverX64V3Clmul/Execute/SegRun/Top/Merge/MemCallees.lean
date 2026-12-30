module

public import ProverX64V3Clmul.DropGlue.ExecResult.Spec
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvErr
public import ProverX64V3Clmul.Execute.WalkMem.CallHoleOf
public import ProverX64V3Clmul.Execute.WalkMem.MemOfCalls
import ProverAsm.Heavy

/-!
# The callees of a merge's events in `segments::run`, from the C library's contracts (x86-64)

The merge calls `Mem::grow`, `Mem::link`, `Mem::conflict` and `Mem::spread` with `c.S + walkFrame` bytes of stack and
carries the hole itself: each contract with the hole kept, from the ones at the runtimes that also own bytes of it.

- `EvCallees.of_lib`: the four, and `TABLE` at the entry;
- `EvDrops.of_lib`: `free` and the drop glue of `Result<(), ExecError>`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Hints (DlogTableAt)
open ProverX64V3Clmul.Execute.WalkMem

public section

variable [Host] {c : Ctx} {S0 : Nat}

/-- **The events' callees on the `Mem`**. -/
theorem EvCallees.of_lib (hp : MemFnsPlaced) (hc : LibSpecs c.rt S0) (hS : S0 ≤ c.S)
    (ht : DlogTableAt c.σ0 c.m0.dmem c.tb0) : EvCallees c where
  grow := memGrowHole_of_holed fun _ hH ↦ memGrow_of_lib hp (hc.holed hH) (by
    show S0 + 176 ≤ c.S + 2688; omega)
  link := memLinkHole_of_holed fun _ hH ↦ memLink_of_lib hp (hc.holed hH) (by
    show S0 + 248 ≤ c.S + 2688; omega)
  conflict := memConflictHole_of_holed fun _ hH ↦ (memConflict_of_lib hp (hc.holed hH) (by
    show S0 + 656 ≤ c.S + 2688; omega)).wide
  spread := memSpreadHole_of_holed fun _ hH ↦ memSpread_of_lib hp (hc.holed hH) (by
    show S0 + 1008 ≤ c.S + 2688; omega)
  table0 := ht

/-- **The callees that give an error's block back.** -/
theorem EvDrops.of_lib {k : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.code k)
    (hdk : DfKept) (hc : LibSpecs c.rt S0) (hS : S0 ≤ c.S) : EvDrops c :=
  ⟨hc.free.up (by omega),
    DropGlue.ExecResult.execResultDropH_spec hp hdk hc.free (by show S0 + 16 ≤ c.S + 2688; omega)⟩

end

#guard_axioms EvCallees.of_lib
#guard_axioms EvDrops.of_lib

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
