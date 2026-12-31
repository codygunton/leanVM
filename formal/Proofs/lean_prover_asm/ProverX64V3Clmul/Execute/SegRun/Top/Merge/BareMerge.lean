module

public import ProverX64V3Clmul.Execute.SegRun.Top.CtxDef
public import ProverX64V3Clmul.Execute.WalkMem.BareKit
public import ProverX64V3Clmul.Execute.WalkMem.CallHoleErr
import ProverAsm.Heavy

/-!
# When the merge of `segments::run` has no capacity overflow (x86-64)

`BareMerge c`: the functions and the lines of the program of the call `c` have few bytes, and `Mem::conflict` and `Mem::spread` stop for such a program only at a failed allocation. The merge's theorems stop at a capacity
overflow only where this is false. So they need only the contracts for each program (`EvCallees`), and who has the stronger two gets the narrow stop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Runtime (SpecOrFail FailStop)

@[expose] public section

/-- **The functions and the lines of the program of `c` have few bytes, and the two callees that print them have the narrow contracts.** -/
def BareMerge [Host] (c : Ctx) : Prop :=
  ShortKit c.K ∧ MemConflictBareHoleSpec c.rt (c.S + walkFrame) ∧ MemSpreadBareHoleSpec c.rt (c.S + walkFrame)

end

public section

variable [Host] {l : Int64} {P F G : MachineData → Prop} {Q : MachineData → MachineData → Prop} {N : Prop}

/-- A contract, and where `N` holds one with the stop `F`: the stop is where `N` is false, or `F`. -/
theorem specOrFail_or (h : SpecOrFail l P G Q) (hs : N → SpecOrFail l P (fun m ↦ G m ∧ F m) Q) : SpecOrFail l P (fun m ↦ G m ∧ (N → F m)) Q := fun m hm ↦ by
  by_cases hN : N
  · exact (hs hN m hm).mono fun _ h ↦ h.imp_right (·.imp fun h ↦ ⟨h.1, fun _ ↦ h.2⟩)
  · exact (h m hm).mono fun _ h ↦ h.imp_right (·.imp fun h ↦ ⟨h, fun h' ↦ absurd h' hN⟩)

/-- The same from a contract that stops at each allocation failure. -/
theorem specOrAlloc_or (h : Shim.SpecOrAlloc l P Q) (hs : N → SpecOrFail l P F Q) : SpecOrFail l P (fun m ↦ N → F m) Q := fun m hm ↦ by
  by_cases hN : N
  · exact (hs hN m hm).mono fun _ h ↦ h.imp_right (·.imp fun h _ ↦ h)
  · exact (h m hm).mono fun _ h ↦ h.imp_right (.of_alloc fun h' ↦ absurd h' hN)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Merge.specOrFail_or
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Merge.specOrAlloc_or
