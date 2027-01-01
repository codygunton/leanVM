import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
import ProverX64V3Clmul.Execute.ExecOnce.FixedAtProve
import ProverX64V3Clmul.Runtime.Witness.Joint.BuildPool
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverAsm.Heavy

/-!
# P.05: the approved text against the landed one

`p05` is the text of the row, with the corrections approved on 31 December 2026. It is `Frozen.P05.P05Fixed` by definition (`p05_eq`), so the landed theorem proves it (`p05_holds`). The text that was fixed first is `Frozen.P05.P05`
(`FrozenText.lean`).
-/

namespace Deployment.P05.Target

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime
open Wave0.Runtime Frozen.P05

/-- **P.05: the pool's setup, its waits, and its state where each part of the prover returns.** This is the corrected text. The project's coordinator approved it on 31 December 2026, by delegation from the maintainer.

**The reason.** Two clauses of the text that was fixed first can not be proved. The one on the return of a table's fill lets a window hold the caller's `IN_TASK` byte, and then asks for two values of it. The one on the build's progress
lacks facts on its state, on the stacks and on the placed code that the proof needs. And no clause spoke of a build that starts with no pool.

**Where it is weaker than the first text**, that is, it has more premises:

- `P05TableFillReturnFixed`: `Entry` for the state at the call, in place of `TableFillPre`; `ClaimStack`; `keccak_f` is placed (`FillBodiesMore`);
- **the claims and the callees that stop only at a failed allocation**, where the first text has contracts with any stop entry: the segments' claims in `P05DispatchFixed`, the functions that grow a `Vec` in `P05DispatchDf`, `P05AppendReturnFixed` and
  `P05BuildProgressFixed`, and there `block_lanes_into`. The placed code gives them (`reserve_core_if`, `event_abort`, `ReserveS.of_placed`, `BlockLanesS.of_placed`; for the claims `segRun_libs`);
- `P05BuildProgressFixed`: `TausFit`, the exponent of each table's height is below 64; `S + 2728 ≤ Sw`, `ClaimStack`, `13696 ≤ Ss` and `S + 512 ≤ Sp`; twelve more functions are placed (`BuildBodiesMore`).

**Where it is stronger**, that is, it asks less or says more:

- `P05BuildProgressFixed`: `BuildPreHeld` in place of `BuildPre`, so the buffer of `bytecode_count` can be at a multiple of 4, and the read-only data can share bytes; and the premises that the proof does not use are gone, among them
  `P05TableFillReturn` and the contracts of three jobs that nobody has proved;
- `P05DispatchFixed`, `P05BuildEntryFrozen`, `BuildColdSetupTight` and `P05FreshPlacementFrozen`: today's `ImageLink`, which lets a linker merge equal constants;
- `Wave0.Runtime.P05ClaimLib` and `P05DispatchFixed`: `LibDf`, or its part on `POOL`'s setup, in the place of `DfKept`. Only `bcmp` and the two setups are asked to return with the direction flag clear. `DfKept`, that no step of the process sets it, is false for a C library that copies backwards. Changed on 31 December 2026;
- `P05BuildNoPool` is new: the build that sets the pool up itself;
- the ends of a run that does not return, in place of any stop entry (`AtStop`, `ColdStop`, `SetupStop`). `P05TableFillReturnFixed`: a stop only where a row of the trace is not one of its table. `P05DispatchFixed` and `BuildColdSetupTight`: the named ends of `POOL`'s setup
  (`PoolInitEnd`), and in the dispatches a failed allocation in a claim. `P05AppendReturnFixed`, `P05BuildProgressFixed` and the way of `finish` in `P05DispatchFixed`: a failed allocation. Past a fact of the inputs there is more: in `finish` a
  capacity overflow where the lanes' list does not fit (`LanesFit`), in the build any stop entry where `StopFacts` fails. `WarmStart.build` has `StopFacts` and the right rows for the prover's own call.

**The ends that are not narrowed.** `P05Setup` repeats the contracts of `POOL`'s and `TOPOLOGY`'s setups that are premises here (`RuntimeContracts`), with the ends that these contracts have.

Neither text gives the other. The other clauses are those of the first text, word for word.

**Examples.** On one model host with the pinned code, all premises hold together at one state: of the clause on the build with one thread (`build_together`), and of the clause on the fills with one thread (`fill_together`) and with a pool
of two (`fill_two`). **No example is shown for `P05BuildNoPool`**, the clause without a pool, and `SetupConditions` in it is shown for no process.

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
