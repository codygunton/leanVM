module

public import ProverX64V3Clmul.Shim.PoolEntry.Entry
public import ProverX64V3Clmul.Shim.PoolEntry.Placement
public import ProverX64V3Clmul.Shim.PoolEntry.Progress
public import ProverX64V3Clmul.Shim.PoolEntry.Wait
import ProverAsm.Heavy

/-!
# The clauses of P.05 that hold for each state (x86-64)

**`P05Rest`**: the statement `P05` of the pool, without its two clauses on the table fills and on the build's progress, in the same words and with the same four premises. **`p05Rest`** proves it with no premise beside these.

**Not said**: the two clauses. `P05` asks them for each state with their preconditions; `Fill.lean` and `Build.lean` prove them from what these preconditions lack, and `FillInTask.lean` says what the
first one gives at a call with `IN_TASK` in a window.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The setups of `TOPOLOGY` and `POOL`, and `Once::call`: the contracts of the machine's calls. -/
def P05Setup [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  TopologyInitSpec rt S tb ∧ PoolInitSpec rt S tb off ∧ OnceCallSpec rt S

/-- **`P05` without the clauses on the table fills and on the build's progress.** `S`: the stack of the runtime's calls; `Sw`: of a worker's claims. -/
def P05Rest [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  S ≤ Sw → cell = tb + addrOf workerIdDtpoffLabel → ScratchDtpoff off →
  RuntimeContracts rt S Sw tb cell off →
  P05Setup rt S tb off ∧ P05Wait rt S Sw cell off ∧ P05HoleWait rt S Sw cell off ∧
  P05ClaimLib rt tb cell off ∧ P05Dispatch rt S tb cell off ∧
  (∀ Sbuild, P05BuildEntry rt Sbuild tb off) ∧
  (∀ Si, S ≤ Si → P05BuildColdSetup rt Si tb off) ∧
  P05FreshPlacement rt S tb off ∧ P05PreservePlacement rt cell ∧
  P05AppendReturn rt S Sw tb cell off

end

public section

/-- **It holds**, for every runtime, stack and thread base. -/
theorem p05Rest [Host] {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off : Nat} : P05Rest rt S Sw tb cell off := fun _ _ _ h ↦ by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, t1, t2, -, t3⟩ := id h.1
  exact ⟨⟨t1, t2, t3⟩, ProverX64V3Clmul.Shim.PoolEntry.p05_wait h, ProverX64V3Clmul.Shim.PoolEntry.p05_holeWait (ProverX64V3Clmul.Shim.PoolEntry.p05_wait h), ProverX64V3Clmul.Shim.PoolEntry.p05_claimLib, ProverX64V3Clmul.Shim.PoolEntry.p05_dispatch, fun _ ↦ ProverX64V3Clmul.Shim.PoolEntry.p05_buildEntry, fun _ _ ↦ ProverX64V3Clmul.Shim.PoolEntry.p05_buildColdSetup,
    ProverX64V3Clmul.Shim.PoolEntry.p05_freshPlacement rt S tb off, ProverX64V3Clmul.Shim.PoolEntry.p05_preservePlacement rt cell, ProverX64V3Clmul.Shim.PoolEntry.p05_appendReturn⟩

end

end Wave0.Runtime

#guard_axioms Wave0.Runtime.p05Rest
