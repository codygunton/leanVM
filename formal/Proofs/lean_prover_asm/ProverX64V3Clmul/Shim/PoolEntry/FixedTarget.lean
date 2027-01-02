import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
import ProverX64V3Clmul.Execute.ExecOnce.FixedAtProve
import ProverX64V3Clmul.Runtime.Witness.Joint.BuildPool
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverAsm.Heavy

/-!
# P.05: the statement and the theorem that proves it

`p05` is the text of the row. It is `Frozen.P05.P05Fixed` by definition (`p05_eq`), so its theorem proves it (`p05_holds`).
-/

namespace Deployment.P05.Target

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime
open Wave0.Runtime Frozen.P05

/-- **P.05: the pool's setup, its waits, and its state where each part of the prover returns.**

**Premises of single clauses, and why.**

- `P05TableFillReturnFixed`: the state at the call has `Entry`, which keeps each window off the caller's `IN_TASK` byte. A window over it would ask for two values of that byte. Beside it: `ClaimStack`, and `keccak_f` is placed (`FillBodiesMore`).
- `P05BuildProgressFixed`: the facts on its state, on the stacks and on the placed code that the proof needs. `TausFit`, the exponent of each table's height is below 64; `S + 2728 ≤ Sw`, `ClaimStack`, `13696 ≤ Ss` and `S + 512 ≤ Sp`; the
  placed functions (`BuildBodiesMore`). Its state has `BuildPreHeld`, so the buffer of `bytecode_count` can be at a multiple of 4, and the read-only data can share bytes.
- `P05DispatchFixed`, `P05BuildEntryFrozen`, `BuildColdSetupTight` and `P05FreshPlacementFrozen`: `ImageLink`, which lets a linker merge equal constants.
- `Wave0.Runtime.P05ClaimLib` and `P05DispatchFixed`: `LibDf`, or its part on `POOL`'s setup. Only `bcmp` and the two setups are asked to return with the direction flag clear. That no step of the process sets it (`DfKept`) is not
  asked: it is false for a C library that copies backwards.
- `P05DispatchFixed`, `P05AppendReturnFixed` and `P05BuildProgressFixed`: the segments' claims, the functions that grow a `Vec` and `block_lanes_into` stop only at a failed allocation. The placed code gives this (`reserve_core_if`, `event_abort`,
  `ReserveS.of_placed`, `BlockLanesS.of_placed`; for the claims `segRun_libs`).

`P05DispatchFixed` has no clause on a dispatch with one thread: a launch of the segments has two threads or more (`P05LaunchTwoThreads`), and the code tests it before the launch.

`P05BuildNoPool` is the build that starts with no pool and sets it up itself.

**The ends of a run that does not return.**

- `P05DispatchFixed` and `BuildColdSetupTight`: the named ends of `POOL`'s setup (`PoolInitEnd`), and in the dispatches a failed allocation in a claim. In `finish` also a capacity overflow, only where the lanes' list does not fit (`LanesFit`).
- `P05AppendReturnFixed`: a failed allocation.
- `P05BuildProgressFixed`: a failed allocation; any stop entry only where `StopFacts` fails.
- `P05TableFillReturnFixed`: a stop only where a row of the trace is not one of its table. `WarmStart.build` has `StopFacts` and the right rows for the prover's own call.
- `P05Setup` repeats the contracts of `POOL`'s and `TOPOLOGY`'s setups that are premises here (`RuntimeContracts`), with the ends that these contracts have.

**Examples.** On one model host with the pinned code, all premises hold together at one state: of the clause on the build with one thread (`build_together`), and of the clause on the fills with one thread (`fill_together`) and with a pool
of two (`fill_two`). `BuildRun/Stops.lean` (`no_pool_conditions`) is the one for `P05BuildNoPool`, the clause without a pool, with `SetupConditions`: its heap is full, so that run stops at its first allocation.

**At the prover's own call**, for one given execution, `p05_fixed_at_prove` gives the premises, but for `SetupConditions`. -/
def p05 [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  S ≤ Sw → cell = tb + addrOf workerIdDtpoffLabel → ScratchDtpoff off →
  RuntimeContracts rt S Sw tb cell off →
  P05Setup rt S tb off ∧ P05Wait rt S Sw cell off ∧ P05HoleWait rt S Sw cell off ∧
  Wave0.Runtime.P05ClaimLib rt tb cell off ∧ P05DispatchFixed rt S tb cell off ∧
  (∀ Sbuild, P05BuildEntryFrozen rt Sbuild tb off) ∧
  (∀ Si, S ≤ Si → ProverX64V3Clmul.Shim.PoolEntry.BuildColdSetupTight rt Si tb off) ∧
  P05FreshPlacementFrozen rt S tb off ∧ P05PreservePlacement rt cell ∧
  P05AppendReturnFixed rt S Sw tb cell off ∧
  (∀ Sf Sd, P05TableFillReturnFixed rt S Sw Sf Sd cell tb off) ∧
  (∀ Sbuild, S + 8 ≤ Sbuild → P05BuildProgressFixed rt S Sw Sbuild tb cell off) ∧
  P05BuildNoPool rt tb off

theorem p05_eq [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Deployment.P05.Target.p05 rt S Sw tb cell off = Frozen.P05.P05Fixed rt S Sw tb cell off := rfl

theorem p05_holds [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Deployment.P05.Target.p05 rt S Sw tb cell off := Frozen.P05.p05_fixed

#guard_axioms p05_eq
#guard_axioms p05_holds

end Deployment.P05.Target
