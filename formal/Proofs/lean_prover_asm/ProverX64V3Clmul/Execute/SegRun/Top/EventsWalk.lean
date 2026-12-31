module

public import ProverX64V3Clmul.Execute.SegRun.Top.WorkerCode
public import ProverX64V3Clmul.Execute.WalkMem.Success
import ProverAsm.Heavy

/-!
# P.06, clause 1 of `completedEvents`: the serial `walk::<Mem>`, with `WalkIn` (x86-64)

`WalkClause` is the frozen clause 1 with these changes only:

- new premise `WalkMem.WalkIn stop x` (question I): the early stop names a stream that the run has, and the run's lists are within its steps;
- `K.Held = EventsAt` is dropped: the proof does not use it, and `EventsAt` is not a definition on main;
- the stops are `AllocAbort` (main's), the frozen `AllocationAbort`'s counterpart.

`walkClause` proves it from `walkMem_success`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (walk WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (MemWalkKit WalkMemPre WalkMemPost)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **P.06, clause 1** (changed form): see the module's docstring. -/
def WalkClause [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  (addrOf ".LCPI195_0").toNat % 32 = 0 →
  (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 →
  PinnedCalleePlacement fns workerCode → DfKept →
  ∀ (K : MemWalkKit) (S k : Nat), libcStack + 3344 ≤ S → Placed ExecuteMem.code k →
    ∀ σ plan prog (x : WalkState GPow) es stop bl tb r,
      walk plan stop x.2.2 x.1 x.2.1 = .ok r → WalkMem.WalkIn stop x →
      ∀ entry, WalkMemPre K rt S σ plan prog x es stop bl tb entry →
        Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨
          st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧
          WalkMemPost K rt S σ plan prog x es stop bl entry st.data)
          ⟨entry, Host.addrOf k⟩

/-- The bodies of the serial walk are in `workerCode`. -/
theorem walkMemCode_sub : WalkMem.walkMemCode ⊆ workerCode := by
  intro b hb
  simp only [WalkMem.walkMemCode, WalkMem.walkHintsCode, WalkMem.walkFmtCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  repeat' (rcases hb with hb | hb)
  all_goals simp only [workerCode, walkCode, mergeCode, errorFormatCode, dispatchCode, List.mem_append, List.mem_cons, true_or, or_true]

/-- **It holds**, from `walkMem_success`. -/
theorem walkClause [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64} :
    WalkClause fns rt libcStack workerStack tls cell off := by
  intro hRC hal' _ hpin _ K S k hS hk σ plan prog x es stop bl tb r hw hin entry hpre
  exact WalkMem.walkMem_success hRC hal' (fun b hb ↦ hpin.1 (walkMemCode_sub hb)) hpin.2 hS hk hw hin hpre

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.walkClause
