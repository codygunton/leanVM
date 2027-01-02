module

public import ProverX64V3Clmul.Pool.Leaves.Site
public import ProverAsm.Runtime.X64.CauseDispatch
public import ProverAsm.Runtime.X64.SitesCause
public import ProverAsm.Contract.Prove.Cut
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockFill

/-!
# The claims of `build_leaves`' dispatch, as the pool's contract takes them

`prove_balance` publishes the job of `build_leaves` at directive 2499. The pool runs its claims at the same time, so the contract of `drain` asks of each claim a walk that reads and writes its own bytes only,
cut where it calls the allocator (`ClaimRunAlloc`). `LeavesRun` is that statement for this job; `buildLeaves_jobSpec` is the contract of a claim that runs alone.
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.BalanceCallees ProverX64V3Clmul.Pool.Leaves

@[expose] public section

/-- **The calls by which a claim can fail**: the allocations of `LeafBlock::fill`, placed at `kf`. -/
def leafCalls [Host] (kf : Nat) : List LibSite := allocsOf ProverX64V3Clmul.Bus.LeafBlockFill.code kf 0 ProverX64V3Clmul.Bus.LeafBlockFill.code.length

/-- **Each claim of the leaves' job in its own bytes**, on `S` bytes of stack: it reads the job's inputs, writes its tasks' slots (`leavesW`), keeps no block, and leaves in its slots what the tasks write (`leavesEff`);
or an allocation of `LeafBlock::fill` was refused and the process ends. Conditions on the job: as in `BuildLeavesJobSpec`; and, as a claim allocates, the runtime's GOT slots are pairwise apart and off the job's bytes. -/
def LeavesRunAt [Host] (rt : Runtime) (S kf : Nat) (cell : BitVec 64) : Prop :=
  ∀ (T : Nat) (tbs : Nat → BitVec 64) (y : LeavesJob) (vt : BitVec 64), LeavesFilled y → LeavesRoom y →
    runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) → (∀ q, LeavesJ y q → GotApart q 1) →
    ∃ N : Claim → Nat, ClaimRunAlloc rt S T tbs False (leavesJob y vt) cell (LeavesInv y) (LeavesJ y) (leavesEff y) (leavesW y) (fun _ ↦ y.inputs) N (ClaimNull (leafCalls kf))

/-- **`LeavesRunAt` for each cause of a refused request**, as the contract of the pool takes it. -/
def LeavesRun [Host] (rt : Runtime) (S kf : Nat) (cell : BitVec 64) : Prop := ∀ short : Prop, @LeavesRunAt (Host.because short) rt S kf cell

end

end ProverAsm.Bus.X64.Balance.Leaves
