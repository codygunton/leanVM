import ProverX64V3Clmul.Execute.W0Probe.Frozen
import ProverX64V3Clmul.Execute.WalkMem.Success
import ProverX64V3Clmul.Execute.WalkMem.WalkIn
import ProverAsm.Model.Segments.SizesDispatch
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadBounds
import ProverAsm.Heavy

/-!
# Clause 1 of `Wave0.Execution.completedEvents`, with `WalkIn`

`WalkClause`: the proposed clause, the frozen one with one more premise, `WalkMem.WalkIn stop x`: a `Stop::At` names a stream of the run, and the run's lists
are within its steps (`SizesBy`). `walk_clause`: it holds, from the premises that `completedEvents` has.
`walkClause_of_frozen`: the frozen clause gives it.

`WalkIn` puts no condition on the public input: each caller of `walk::<Mem>` has it.

- `execute_once`, `Stop::Never` from the seed: `walkIn_seed` here at `seedOf p` (`SizesBy.of_seed`), for every decoded program `p`;
- `segments::run`, the first walk of a pass, `Stop::First`: `WalkMem.WalkIn.first`, from `SizesBy`;
- `segments::run`, the walks to a mark, `Stop::At`: `WalkMem.WalkIn.at_mark`, from `SizesBy`, the plan's bounds (`PlanWF`) and the marked list;
- `SizesBy` at each of these states: `SizesBy.of_seed` at the seed, kept by a serial run (`SizesBy.reaches`) and by a merged dispatch (`sizesBy_dispatch`);
  so the passes of `segments::run` keep it (`SegRun.Top.Serial.LoopBy.call`, `LoopBy.pass`).
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (Mem Run WalkState ExecError walk)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Execute

/-- **The functions that `walk::<Mem>` reaches are in the frozen list.** -/
theorem walk_sub_worker : WalkMem.walkMemCode ⊆ workerCode := by
  simp only [WalkMem.walkMemCode, WalkMem.walkHintsCode, WalkMem.walkFmtCode, workerCode, walkCode, mergeCode, errorFormatCode, dispatchCode,
    List.cons_append, List.nil_append, List.cons_subset, List.nil_subset, List.mem_cons, true_or, or_true, and_true]

/-- **Clause 1 of `completedEvents`, the state at the entry within its bounds** (`WalkIn`). -/
def WalkClause [Host] (rt : Runtime) (libcStack : Nat) : Prop :=
  ∀ (K : WalkMem.MemWalkKit) (S k : Nat),
   K.Held = EventsAt → libcStack + 3344 ≤ S → Placed ExecuteMem.code k →
   ∀ σ plan prog (x : WalkState GPow) es stop bl tb b m r ks,
     walk plan stop x.2.2 x.1 x.2.1 = (.ok (b, m, r, ks) : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) →
      WalkMem.WalkIn stop x → ∀ entry, WalkMem.WalkMemPre K rt S σ plan prog x es stop bl tb entry →
       Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
         st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧
         WalkMem.WalkMemPost K rt S σ plan prog x es stop bl entry st.data)
         ⟨entry, Host.addrOf k⟩

/-- **Clause 1 holds**, from `completedEvents`' premises. -/
theorem walk_clause [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64}
    (hc : RuntimeContracts rt libcStack workerStack tls cell off) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0)
    (_htable : (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0) (hp : PinnedCalleePlacement fns workerCode) (hdk : DfKept) :
    WalkClause rt libcStack :=
  fun _ _ _ _ hS hk _ _ _ _ _ _ _ _ _ _ _ _ hw hin _ hpre ↦
    WalkMem.walkMem_success hc hal (List.Subset.trans walk_sub_worker hp.1) hp.2 hdk hS hk hw hin hpre

/-- **The frozen clause gives the proposed one**, under `completedEvents`' premises: `WalkClause` asks no more than the frozen text. -/
theorem walkClause_of_frozen [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64}
    (h : completedEvents fns rt libcStack workerStack tls cell off) (hc : RuntimeContracts rt libcStack workerStack tls cell off)
    (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) (htable : (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0)
    (hp : PinnedCalleePlacement fns workerCode) (hdk : DfKept) : WalkClause rt libcStack :=
  fun K S k hK hS hk σ plan prog x es stop bl tb b m r ks hw _ ↦
    (h hc hal htable hp hdk).1 K S k hK hS hk σ plan prog x es stop bl tb b m r ks hw

/-- **The seed that P.06 hands over has `WalkIn`**, for every program: its witness and its public input are arbitrary. -/
theorem walkIn_seed (p : ProverAsm.Model.Shim.Program) : WalkMem.WalkIn .never (seedOf p) :=
  ⟨nofun, .of_seed (fun _ ↦ rfl) rfl rfl (Nat.zero_le _)⟩

-- The producers in `segments::run`.
#check @WalkMem.WalkIn.first
#check @WalkMem.WalkIn.at_mark
#check @ProverAsm.Model.Segments.SizesBy.reaches
#check @ProverAsm.Model.Segments.sizesBy_dispatch
#check @SegRun.Top.Serial.LoopBy.call
#check @SegRun.Top.Serial.LoopBy.pass

#guard_axioms walk_sub_worker
#guard_axioms walk_clause
#guard_axioms walkClause_of_frozen
#guard_axioms walkIn_seed

end Wave0.Execution
