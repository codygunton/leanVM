module

public import ProverAsm.Contract.Prove.BuildCallsAt118
public import ProverAsm.Witness.SetupConditions
public import ProverX64V3Clmul.Shim.PoolEntry.EntryFrozen
public import ProverX64V3Clmul.Shim.PoolEntry.FrozenOf
public import ProverX64V3Clmul.Shim.PoolEntry.ColdSetupTight
public import ProverAsm.Layout.X64.Build.Stops
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Shim.PoolEntry.Build
import ProverX64V3Clmul.Runtime.FewThreads
import ProverX64V3Clmul.Execute.SegRun.Launch.Names
import ProverX64V3Clmul.Runtime.SetupNarrow
import ProverX64V3Clmul.Shim.PoolEntry.Fill
import ProverX64V3Clmul.Shim.PoolEntry.FillPart
import ProverX64V3Clmul.Shim.PoolEntry.FillInTask
import ProverAsm.Contract.Prove.ProgressTaus
import ProverAsm.Contract.Prove.ProgressLibs
import ProverAsm.Contract.Prove.WarmBuild
import ProverAsm.Layout.X64.Build.S4.Run
import ProverAsm.Layout.X64.Build.CalleesAlloc
import ProverAsm.Layout.X64.Build.ShapePlaced
import ProverAsm.Layout.X64.Build.PoolStart
import ProverAsm.Layout.TableFill.Spec
import ProverAsm.Layout.TableFill.Keccak.Claim
import ProverAsm.Heavy

/-!
# P.05 with the facts that its frozen words lack (x86-64)

`P05Fixed` is the frozen `P05` with changes in two of its twelve clauses, with narrower ends in five, with a weaker condition on the linked file in four, and with one more clause. **`p05_fixed`** proves it, with no premise. The changes:

- **the return of a table's fill** (`P05TableFillReturnFixed`): the state at the call is the entry that the proof of the fill starts from (`Entry`), in place of `TableFillPre`. The frozen `TableFillPre` lets a window hold
  the caller's `IN_TASK` byte. New premises: the stack of a claim (`ClaimStack`), and the placed code of `keccak_f`;
- **the build's progress** (`P05BuildProgressFixed`): the state at 118 has `BuildPreHeld` in place of the frozen `BuildPre`, and the exponent of each table's height is below 64 (`TausFit`). New premises: four relations
  between the stacks, and the placed code of the functions that the build runs and `BuildBodies` does not name (`BuildBodiesMore`). Dropped: the premises that the proof does not use;
- **the build with no pool** (`P05BuildNoPool`), new: a build that starts with no pool and two threads or more. `BuildPreHeld` is false there. The clause says what the build does to the pool, and what each call of a table's
  fill gets, before and after the setup. The setup of `POOL` ends only at one of the seven named ends of its contract (`PoolInitEnd`); under the conditions of the two setups (`SetupConditions`) at one of the ends of `PoolSetupEnd`, with more said of the cause;
- **the linked file** in `P05Dispatch`, `P05BuildEntry`, `P05BuildColdSetup` and `P05FreshPlacement`: today's `ImageLink`, in place of the frozen one, which asks that the read-only objects are pairwise apart. A linker that merges
  equal constants can make that false. Each of these four clauses gives the frozen one (`coldProgress`, `buildEntry`, `buildColdSetup`, `freshPlacement`);
- **the segments' dispatch with one thread**: the two frozen clauses on it (`P05InlineSegmentEntry`, `P05InlineSegmentExit`) are not in `P05Fixed`, as no launch has fewer than two threads; `P05LaunchTwoThreads` says that in their place;
- **where a run ends that does not return.** A fill ends at a stop only where a row of the trace is not one of its table. The setup of `POOL` ends at a named end of its contract, in the dispatches (`PoolEndIn`) and in the build's first setup
  (`BuildColdSetupTight`). The segments' dispatch, `finish`, `RowSet::append` and the build's progress end at a failed allocation, as their claims and callees do by premise. Past a fact of the inputs there is more: for `finish` a capacity overflow where
  the lanes' list does not fit (`LanesFit`), and for the build any stop entry where `StopFacts` fails.

**`BuildPreHeld` asks less than the frozen `BuildPre`**: the buffer of `bytecode_count` is at a multiple of 4, not of 8, and the read-only data can share bytes with each other. `BuildPre.today` and `BuildPre.held` give it.

**Dropped premises of the build.** One of them is `P05TableFillReturn`: where that is false, the frozen clause says nothing. Three are contracts of jobs of which the package has no proof (`PadTailJobSpec`,
`MemoryImageJobSpec`, `BytecodeCountersJobSpec`).

**The relation to the frozen words.** Neither text is shown to give the other. The new clauses speak of fewer states where the frozen precondition lacks `Entry` or `TausFit`, and of more states and hosts for the rest. The
other clauses are the frozen ones, or give them.

**It applies at the prover's own calls**: `p05_fixed_at_prove` (`ProverX64V3Clmul/Execute/ExecOnce/FixedAtProve.lean`).
-/

namespace Frozen.P05

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (TausFit BuildPreHeld)
open ProverAsm.Contract.Prove.EntryImage hiding LinkOk ImageLink PoolPlaces PoolWarm ReadyState LeftReady SetUp
open Wave0.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)

@[expose] public section

/-- **The stack of a claim of a fill**: the frame of `KECCAK`'s claim and a call of the library, or of `keccak_f`, below it. -/
def ClaimStack (rt : Runtime) (Sd : Nat) : Prop := rt.budget + 51608 ≤ Sd ∧ 51888 ≤ Sd

/-- A function that a fill's claim runs and `FillBodies` does not name: `keccak_f`. -/
def FillBodiesMore : List (List Directive) := [ProverX64V3Clmul.Keccak.Keccak256KeccakF.code]

open ProverX64V3Clmul.Witness in
/-- The functions that the build runs and `BuildBodies` does not name: two of the `KECCAK` witness, `Table::padding` of the tables, and the sort of `split_stack`. -/
def BuildBodiesMore : List (List Directive) :=
  [ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code, ProverX64V3Clmul.Keccak.WitnessXor.code,
    TablePadding.code, TablePadding2.code, TablePadding3.code, TablePadding4.code, TablePadding5.code,
    SplitStackClosure1Closure0.code, SplitStackClosure1Closure05.code, SplitStackClosure1Closure03.code,
    SplitStackClosure1Closure04.code, SplitStackClosure1Closure02.code]

open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64 in
/-- **The return of a table's fill**: the frozen `P05TableFillReturn` with `Entry` in place of `TableFillPre`, with `FillBodiesMore` and `ClaimStack`, and without the premise on the claims of the fill, which these two give.

The run ends at a stop only where some row of the trace is not one of its table (`OpsFit` fails): then the fill panics. Where the rows are right it returns. `WarmStart.build` has them right
at the prover's own calls (`opsFit_of_run`). -/
def P05TableFillReturnFixed [Host] (rt : Runtime) (S Sw Sf Sd : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ FillBodies ++ FillBodiesMore) → RuntimeContracts rt S Sw tb cell off →
  S ≤ Sd → Sd ≤ Sw → S + 72464 ≤ Sf → 72464 + Sd + drainFrame ≤ Sf →
  ClaimStack rt Sd → MemSpecs rt rt.budget →
  ∀ v kind, (v, kind) ∈ tableKinds →
  ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    ProverAsm.Bus.X64.Sort.SpecS (fun st => AtStop st ∧ ¬ OpsFit a.trace a.prog) (Kraken.label! v.fill)
      (fun m => ProverAsm.Layout.TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩ ∧ PoolPlacement σ T p wp cell sc m.dmem)
      (fun m m' =>
        let ctx := reg m .rsi
        let cols := kind.fill (a.ctx kind) a.out
        ∃ σ' lines, DispatchPostAt rt Sf σ σ' p wp cell T sc
          (fun q => InRegions a.regions q ∨ InRange (ctx + 96#64) 8 q ∨
            InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m'.dmem) q)
          m.dmem lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
          ProverAsm.Statement.Commit.UsizeAt m'.dmem (ctx + 96#64) kind.nCommittedColumns ∧
          ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height →
            ProverAsm.Statement.Commit.KsAt m'.dmem a.windows[i].1 (cols.getD i #[]).toList)

open ProverAsm.Contract.Layout in
/-- **The pool over the build**: the frozen `P05BuildProgress` with the two lists of code, `S + 2728 ≤ Sw`, `ClaimStack`, the stacks of the sort and of the padding, and `TausFit`; with `BuildPreHeld` in place of the frozen `BuildPre`; and without the frozen premises
that the proof does not use: the first setup of `POOL`, the wait and the library of a claim, the contracts of the jobs, of `lanes`, of `linear`, of the sort and of `Table::padding`, the claims of the fills, and
`P05TableFillReturn`. No premise here is a clause of P.05.

**Where the run ends.** At 2656, or at a failed allocation (`FailStop`). Only where the arguments do not refute the build's panics (`¬ StopFacts`) it can be at any stop entry. `WarmStart.build` has them for the arguments of the prover's own call
(`stopFacts_of_run`), and there the only other end is a failed allocation. The contracts of `do_reserve_and_handle` and of `block_lanes_into` have the same end (`ReserveS FailStop`, `BlockLanesS FailStop`): `ReserveS.of_placed` and
`BlockLanesS.of_placed` prove them from the placed code. `build_run` proves this for any set of stops with `StopOk`. -/
def P05BuildProgressFixed [Host] (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore) → RuntimeContracts rt S Sw tb cell off →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw →
    S ≤ Si → MemcpySpec rt Sm →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    S + 2728 ≤ Sw → ClaimStack rt SdFill → 13696 ≤ Ss → S + 512 ≤ Sp →
    RustAllocSpec rt S → ProverAsm.Layout.X64.Build.ReserveS FailStop rt S → MemSpecs rt rt.budget →
    ProverAsm.Layout.X64.Build.BlockLanesS FailStop rt Sb → NCommittedSpec →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      ∀ m, BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m ∧ PoolPlacement σ T p wp cell sc m.dmem ∧ TausFit a.layout →
        Eventually (step1 Host.exe) (fun st =>
          (st.pc = Host.addrOf (k + 2656) ∧ ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m st.data ∧
            PoolPlacement σ' T p wp cell { sc with lines := lines } st.data.dmem ∧
            WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) ∨ FailStop st ∨ (AtStop st ∧ ¬ ProverAsm.Layout.X64.Build.StopFacts a)) ⟨m, Host.addrOf (k + 118)⟩

open ProverAsm.Contract.Prove.EntryImage (ColdEndStopOf) in
open ProverAsm.Contract.Prove.Handoff (PoolCutOf) in
open ProverAsm.Layout.X64.Build.S4 (ColdCall WarmCall) in
/-- **The run of a build with no pool from its start `m` at 118**, where `n` threads are detected and the setup of `POOL` ends in `Ep`:

- it comes to 2656 with a pool that is ready and placed, and `IN_TASK` clear; or to a failed allocation; or to an end in `Ep` inside the setup of `POOL` that this run calls, before it returns (`PoolCutOf`);
- for each of the six tables it comes to the call of the fill, or to such a stop. At the call there is no pool yet (`ColdCall`: the fill returns with no pool still, or with the one that it set up), or there is the pool that the build
  set up before (`WarmCall`: the return of `P05TableFillReturnFixed`). -/
def NoPoolRun [Host] (Ep : MachineState → Prop) (rt : Runtime) (Sbuild Si k : Nat) (tb : BitVec 64) (off : Nat) (a : ProverAsm.Contract.Layout.BuildArgs) (n : Nat) (m : MachineData) : Prop :=
  let start : MachineState := ⟨m, Host.addrOf (k + 118)⟩
  let cell := tb + addrOf workerIdDtpoffLabel
  let rt' := ProverX64V3Clmul.Runtime.holeRt rt m.dmem
  let Stp := ColdEndStopOf Ep rt' Si tb off start
  Eventually (step1 Host.exe) (PoolCutOf Ep rt k tb off m) start ∧
  ∀ t < 6, Eventually (step1 Host.exe) (fun s ↦ (ColdCall Stp rt' (Sbuild - 8) Si cell tb off (k + 2113) a t n s ∨
    WarmCall Stp rt' (Sbuild - 8) cell tb off (k + 2113) a t s) ∨ Stp s) start

open ProverAsm.Contract.Prove.EntryImage (ColdLibsDf BuildRest) in
open ProverAsm.Contract.Prove.Handoff (ProgramPowersAt) in
open ProverX64V3Clmul.DispKit (Runs SetupConditions PoolSetupEnd) in
/-- **The build with no pool at 118**, where two threads or more are detected: the first dispatch sets the pool up. The run is `NoPoolRun`, where the setup of `POOL`, if it does not return, is at one of seven ends (`PoolStopFrom`): a failed allocation; no thread made; a failed assertion of std on a thread's attributes; no thread id left; a new thread that could not make or set its thread-local key, or had no memory for a destructor's record; no memory in the C library for a destructor's record of the calling thread; or too many threads for the array of the workers; and with `SetupConditions` for the runs from a
state `s0` that comes to this start, the setup stops only at a `PoolSetupEnd`: a failed allocation, a refused thread, no memory for a destructor's record (`DtorEnd`), or a refused start of a new thread
(`StartRefused`: the thread is at the function that reports a failed `pthread_setspecific`, at the one that prints a failed `pthread_key_create`, or at the C library's `abort`).

**Example**: `no_pool_conditions` (`Runtime/Witness/Joint/BuildRun/Stops.lean`) has all premises at one state whose heap is full, where the run stops at its first allocation; no example is a run that sets the pool up. `p05_fixed_at_prove` has them, but for `SetupConditions`, at the start that a given execution of Prove comes to with no pool. -/
def P05BuildNoPool [Host] (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ k Sbuild Sr Sd S2 Sm Si, ProverAsm.Contract.Prove.PlacedCode.RunCode k → ColdLibsDf rt Sbuild Sr Sd S2 Sm Si tb off → rt.budget ≤ Si →
  ∀ σ x pi κ (img : LeanVM.Semantics.MemoryImage κ) (steps : Array LeanVM.Prover.Step) hold a (m : MachineData),
    ProverAsm.Contract.Prove.Handoff.Entry rt Sbuild σ tb off x pi img steps hold a m → ProgramPowersAt σ m.dmem → BuildRest Sbuild σ tb off a m →
    PoolUninit m.dmem → ∀ n, 2 ≤ n → TopologyAt n m.dmem →
    NoPoolRun (ProverX64V3Clmul.DispKit.PoolStopFrom tb off ⟨m, Host.addrOf (k + 118)⟩) rt Sbuild Si k tb off a n m ∧
    ∀ s0 kl, SetupConditions rt tb off kl ProverAsm.Runtime.Spawn.StartRefused s0 → Runs Host.exe s0 ⟨m, Host.addrOf (k + 118)⟩ →
      NoPoolRun (PoolSetupEnd kl ProverAsm.Runtime.Spawn.StartRefused s0) rt Sbuild Si k tb off a n m

open ProverX64V3Clmul.Execute.SegRun.Top in
/-- **A launch of the segments has two threads or more.** At directive 2006 of `segments::run` (`Launch`) the prediction qualified: it has two segments or more, and at most one for each thread. The code tests this itself, before 2006:
`cmpq $2` at 1101 on the number of segments, and `jb` at 1102 leaves to the serial walk where there are fewer than two.
So the arm for fewer than two threads, the worker's call at 2019 and its return at 2023, is not reached from a launch. -/
def P05LaunchTwoThreads [Host] : Prop :=
  ∀ (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) s t yp p n es bl own σ tb st, Launch c s t yp p n es bl own σ tb st → 2 ≤ c.threads

open ProverX64V3Clmul.Pool.FinishCall in
/-- **The segments' dispatch with a pool, two threads or more at each launch, and `finish` to its call of `RowSet::append`**: the frozen `P05SegmentFinishProgress`, with the ends named, and with `P05LaunchTwoThreads` in the place of its two
clauses on the call with one thread (`P05InlineSegmentEntry`, `P05InlineSegmentExit`), which no launch makes. The claims of the
dispatch stop only at a failed allocation (`AllocAbort`), and so does the dispatch. `finish` stops at a failed allocation; only where the lanes' list does not fit (`¬ LanesFit`) at any allocation failure's entry. -/
def P05SegmentFinishFixed [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (∀ F : SiteG, F.tbs 0 = tb → F.cell = cell → F.off = off →
    type_of% (@ProverX64V3Clmul.Pool.SegRun.seg_dispatch_in ‹Host› (F := F) (rt := rt) (stop := AllocAbort) (hst := allocAbort_ok))) ∧
  P05LaunchTwoThreads ∧
  (∀ F : FinG, F.tbs 0 = tb → F.cell = cell → F.off = off →
    type_of% (@finish_to_append_abort ‹Host› (rt := rt) (F := F)))

open ProverX64V3Clmul.Trace.Append in
/-- **The return of `RowSet::append`** for its six tables: the frozen `P05AppendReturn`, where the run that does not return ends at a failed allocation (`AllocAbort`), as the two functions that grow a `Vec` do for
lists in bounds (`event_abort`, `reserve_core_few`). -/
def P05AppendReturnFixed [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies → RuntimeContracts rt S Sw tb cell off →
  ∀ Sappend Sd (C : CallG), C.tbk = tb → C.cell = cell → C.off = off →
    S ≤ Sd → Sd ≤ Sw → Sd + drainFrame ≤ Sappend →
    type_of% (@Body.append_whole_in ‹Host› AllocAbort inferInstance rt Sappend Sw Sd (C := C))

/-- **The dispatches of the callers**: the frozen `P05Dispatch`, with the ends named. The ends are the named ones of `POOL`'s setup that
this run called (`PoolEndIn`), and a failed allocation in a claim of the segments (`AllocAbort`). -/
def P05DispatchFixed [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies →
  (∀ c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx, c.rt = rt →
    (type_of% (@ProverX64V3Clmul.Execute.SegRun.Top.cold_setup_named ‹Host› (c := c) (tb := tb) (off := off) (Si := S))) ∧
    (type_of% (@ProverX64V3Clmul.Execute.SegRun.Top.seg_cold_named ‹Host› (c := c) (tb := tb) (off := off) (Si := S) (stop := AllocAbort) (hstop := allocAbort_ok)))) ∧
  P05SegmentFinishFixed rt tb cell off

/-- The joined returns: the frozen `P05JoinedReturn` over the three changed clauses, and the build with no pool. -/
def P05JoinedReturnFixed [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  P05AppendReturnFixed rt S Sw tb cell off ∧
  (∀ Sf Sd, P05TableFillReturnFixed rt S Sw Sf Sd cell tb off) ∧
  (∀ Sbuild, S + 8 ≤ Sbuild → P05BuildProgressFixed rt S Sw Sbuild tb cell off) ∧
  P05BuildNoPool rt tb off

/-- **P.05 with the changes**: the frozen `P05` over `P05JoinedReturnFixed`, with today's `ImageLink`. What is new, and why the prover's own call meets it. `p05_fixed_at_prove` has all of it together, for one given execution of Prove.

In `P05TableFillReturnFixed`:

- `Entry`, the entry that the fill's proof starts from: the build makes each call of a fill with a pool in it. `p05_tableFillAtBuild` (`WarmCall`), `ProverAsm/Contract/Prove/BuildCallsAt118.lean`;
- `ClaimStack`, a worker's stack holds the claims of `KECCAK`: the prover's workers have `rt.budget + 51888` bytes. `fillMet_of_call`;
- `FillBodiesMore`, `keccak_f` is placed: it is one of the functions of the pinned prover. `code_at_prover`.

In `P05BuildProgressFixed`:

- `BuildPreHeld`, the state at 118: `progress_run`, `ProverAsm/Contract/Prove/ProgressAt118.lean`;
- `TausFit`, each table's exponent is below 64: `layout_of` gives at most 30. `tausFit_at_prover`;
- `S + 2728 ≤ Sw`, `ClaimStack`, `13696 ≤ Ss`, `S + 512 ≤ Sp`, the stacks of a claim, of the sort and of the padding: the prover's stacks are larger. `premises_at_prover`;
- `BuildBodiesMore`, the other functions that the build runs are placed: they are functions of the pinned prover. `code_at_prover`;
- kept from the frozen text, the bounds on the stacks and the contracts of `__rust_alloc`, of `reserve`, of `block_lanes_into`, of `n_committed_columns` and of the library: `premises_at_prover`.

In `Wave0.Runtime.P05ClaimLib` and `P05DispatchFixed`: `LibDf`, or its part on `POOL`'s setup, in the place of `DfKept`, which is false for a C library that copies backwards;

In `P05BuildNoPool`, a clause of its own:

- `RunCode`, the placed code: `runCode`; `ColdLibsDf`, the library and the stacks, with `POOL`'s setup that returns with the direction flag clear: `ColdLibsDf.of_contracts`; `Entry`, `ProgramPowersAt` and `BuildRest`, the state at 118: `ProgressStart`. `noPoolMet_of_start`;
- `SetupConditions`, only for the named ends: conditions on the library, and on the system at each setup that the run from the call of the prover makes. Not shown for a process, and with them that a new thread's start ends only at `StartRefused`. Without them the setup ends at one of the seven ends of its contract (`PoolInitEnd`).

`ImageLink`, in four clauses: the state at 118 has it (`Entry.link`). Two tables of equal bytes of one group may be at one address.

**Not covered**: that a run does not go on for ever inside a setup is in the contracts of the setups (`PoolInitSpec`), not shown here. -/
def P05Fixed [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  S ≤ Sw → cell = tb + addrOf workerIdDtpoffLabel → ScratchDtpoff off →
  RuntimeContracts rt S Sw tb cell off →
  P05Setup rt S tb off ∧ P05Wait rt S Sw cell off ∧ P05HoleWait rt S Sw cell off ∧
  Wave0.Runtime.P05ClaimLib rt tb cell off ∧ P05DispatchFixed rt S tb cell off ∧
  (∀ Sbuild, P05BuildEntryFrozen rt Sbuild tb off) ∧
  (∀ Si, S ≤ Si → ProverX64V3Clmul.Shim.PoolEntry.BuildColdSetupTight rt Si tb off) ∧
  P05FreshPlacementFrozen rt S tb off ∧ P05PreservePlacement rt cell ∧
  P05JoinedReturnFixed rt S Sw tb cell off

end

public section

variable [Host] {rt : Runtime} {S Sw Sbuild Sf Sd : Nat} {tb cell : BitVec 64} {off : Nat}

private theorem placed_left {l l' : List (List Directive)} (h : BodiesPlaced (l ++ l')) : BodiesPlaced l := fun c hc ↦ h c (List.mem_append_left _ hc)

private theorem placed_right {l l' : List (List Directive)} (h : BodiesPlaced (l ++ l')) : BodiesPlaced l' := fun c hc ↦ h c (List.mem_append_right _ hc)

/-! ## The new words hold -/

/-- The claims of each fill, at a stack with `ClaimStack`. -/
private theorem claims_fixed (hb : BodiesPlaced FillBodies) (hk : BodiesPlaced FillBodiesMore) (h : ClaimStack rt Sd) (kind : ProverAsm.Model.Witness.Tables.TableKind) :
    ProverAsm.Layout.TableFill.FillClaimS rt Sd kind :=
  fillClaimS_placed hb (hk _ (List.mem_singleton_self _)) h.1 h.2 kind

/-- **The return of a table's fill.** -/
theorem p05_tableFillReturn_fixed : P05TableFillReturnFixed rt S Sw Sf Sd cell tb off :=
  fun hb hrc h1 h2 h3 h4 hs hm _ kind hk σ T p wp sc a _ ho m ⟨hE, hP⟩ ↦ by
    have run := fun {Stp} hst hok ↦ ProverX64V3Clmul.Shim.PoolEntry.fillReturn_of_clause
      (ProverX64V3Clmul.Shim.PoolEntry.fillClause_placed (placed_left hb) hrc h1 h2 h3 h4 hm hk
        ((claims_fixed (placed_right (placed_left hb)) (placed_right hb) hs kind).claimAt Stp)) σ T p wp sc a ho hst hok m ⟨hE, hP⟩
    by_cases hO : ProverAsm.Contract.Layout.OpsFit a.trace a.prog
    · exact (run (hO.stop fun _ ↦ False) ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩).mono fun _ h ↦ h.imp_right False.elim
    · exact (run (Stp := AtStop) inferInstance ProverAsm.Layout.TableFill.stopsOk_atStop).mono fun _ h ↦ h.imp_right (⟨·, hO⟩)

open ProverAsm.Contract.Prove.Progress ProverAsm.Layout.X64.Build ProverAsm.Layout.TableFill in
/-- **The pool over the build, without the premises that the proof does not use.** The build gives `Entry` at each call of a fill itself (`S4.fills_run`). -/
theorem p05_buildProgress_fixed : P05BuildProgressFixed rt S Sw Sbuild tb cell off := by
  intro hbm hrc k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm hpk hB hS1 hS2 hSi hcpyM hSb hSl hSp hSf
    hSs hD1 hD2 hD3 hF1 hF2 hF3 hroom hcs hSs2 hSp2 hRA hRes hMem hBL hNC σ T p wp sc a htb hoff m ⟨hpre, hP, hτ⟩
  -- the named ends are stops that the build's run may have
  let Stp : MachineState → Prop := fun st ↦ FailStop st ∨ (AtStop st ∧ ¬ ProverAsm.Layout.X64.Build.StopFacts a)
  have hst : ProverAsm.Layout.X64.Build.StopOk Stp a := ⟨fun _ h ↦ .inl h, (Classical.em _).imp_right fun hf _ h ↦ .inr ⟨h, hf⟩⟩
  have hRes : ReserveS Stp rt S := fun σ v m hm ↦ (hRes σ v m hm).mono fun _ h ↦ h.imp_right .inl
  have hBL : BlockLanesS Stp rt Sb := fun σ d m hm ↦ (hBL σ d m hm).mono fun _ h ↦ h.imp_right .inl
  have hbp := placed_left (placed_left hbm)
  have hbf₀ := placed_right hbp
  have hkf := placed_right (placed_left hbm)
  have hmore := placed_right hbm
  have plB : ∀ {c}, c ∈ BuildBodies → ∃ k, Placed c k := fun hc ↦ hbp _ (List.mem_append_left _ (List.mem_append_right _ hc))
  have hbf : BodiesPlaced (RuntimeBodies ++ FillBodies) := fun c hc ↦ hbp c (by
    simp only [List.mem_append] at hc ⊢
    exact hc.elim (fun h ↦ .inl (.inl h)) .inr)
  obtain ⟨kt, hpT⟩ := plB (c := ProverX64V3Clmul.Pool.Closure0Closure0.code) (by simp [BuildBodies])
  obtain ⟨kj, hpJ⟩ := plB (c := ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code) (by simp [BuildBodies])
  obtain ⟨kR, hpR⟩ := plB (c := ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code) (by simp [BuildBodies])
  obtain ⟨kc, hpC⟩ := plB (c := ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code) (by simp [BuildBodies])
  obtain ⟨km, hpM⟩ := plB (c := ProverX64V3Clmul.Witness.Closure5Closure2.code) (by simp [BuildBodies])
  have plM : ∀ {c}, c ∈ BuildBodiesMore → ∃ k, Placed c k := fun hc ↦ hmore _ hc
  obtain ⟨kL, hpL⟩ := plM (c := ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code) (by simp [BuildBodiesMore])
  obtain ⟨kLin, hpLin⟩ := plM (c := ProverX64V3Clmul.Keccak.WitnessXor.code) (by simp [BuildBodiesMore])
  have hsort : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced := ⟨plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore])⟩
  have hpk2 := paddingKept_placed hrc (fun c hc ↦ hmore c (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [BuildBodiesMore])) hSp2
  have hc : BuildCode k kt kj kR kL kLin kc km := ⟨hpk, hpT, hpJ, hpR, hpL, hpLin, hpC, hpM⟩
  have hz : ProgressSizes rt.budget S Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm := {
    runtime := hrc.1.1.1
    reserve := hB.reserve
    setup := hB.setup
    drain := hB.drain
    sort := hB.sort
    padding := hB.padding
    workerRuntime := hB.workerRuntime
    claim := hB.claim
    linear := hB.linear
    inlineClaim := hB.inlineClaim
    laterCopy := hB.laterCopy
    fillClaim := hB.fillClaim
    fillDrain := hB.fillDrain
    fillLibc := hB.fillLibc
    fillSetup := hB.fillSetup
    jobLow := hS1
    jobHigh := hS2
    setupLow := hSi
    blockLanes := hSb
    lanes := hSl
    pad := hSp
    fill := hSf
    fillLow := hD1
    fillHigh := hD2
    fillJob := hD3
    fillRuntime := hF1
    fillInit := hF2
    fillPool := hF3 }
  have hfs : FillsSpecOn rt Sf cell tb sc.off Stp := by
    rw [hoff]
    intro v kind hk σ T pool wp sc a ho hst m he
    obtain ⟨Stp', hok, hst', hs⟩ := hst.dispatch
    exact (ProverX64V3Clmul.Shim.PoolEntry.fillClause_placed hbf hrc hD1 hD2 hF1 hF3 hMem hk
      ((claims_fixed hbf₀ hkf hcs kind).claimAt Stp') σ T pool wp sc a ho hst' hok m he).mono fun _ h ↦ h.imp_right (hs _)
  obtain ⟨Sr, Sd, S2', hs, h1, h2, h3, h4⟩ := hz.stacks hroom
  have hC := contracts_up hrc.1 h1
  have hf : FillsRun Stp (rt.withBudget S) Sbuild k T p wp cell tb sc :=
    S4.fills_run (Sr := Sr) (Sp := Sp) hpk hs.lib hSf hC.2.2.2.2.2.2.2.2.1 hNC hSp hpk2 (fillsSpecOn_withBudget hfs)
  refine (build_run hc hs (buildLibs_of_contracts hrc hMem hRA hRes hBL htb hoff h1 h2 h3 h4 (.of_placed hsort hSs2) hf)
    hC.2.2.2.2.2.2.2.2.2.2.2.1 hC.2.2.1 hC.1 hcpyM (buildPreAt_withBudget.2 hpre.1) hτ hpre.2).mono fun st hx ↦ ?_
  rcases hx with hx | ⟨hpc, hq⟩
  · exact .inr hx
  refine .inl ⟨hpc, ?_⟩
  obtain ⟨σ', _, -, -, -, -, -, ⟨lines, hd, -, -⟩, -, hit, -, hso, -⟩ := hq
  have h := ProverAsm.Layout.X64.Build.Back.placed_of_build hpre.1 ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩ hd hso
  exact ⟨σ', lines, hd, ⟨h.scratch, h.starts, h.tables, h.buffers⟩, hit⟩

/-! ## The build with no pool -/

open ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff in
/-- **The run of a build with no pool**, for any lists of ends that the two setups have. -/
theorem noPoolRun_of {Et Ep : MachineState → Prop} (hN : ProverX64V3Clmul.DispKit.SetupsEnd Et Ep rt tb off) {k Sr S2 Sm Si κ n : Nat} (K : ProverAsm.Contract.Prove.PlacedCode.RunCode k)
    (B : ColdLibsDf rt Sbuild Sr Sd S2 Sm Si tb off) (hSi : rt.budget ≤ Si) {σ : RtState} {x : Input} {pi : BitVec 64} {img : LeanVM.Semantics.MemoryImage κ} {steps : Array LeanVM.Prover.Step} {hold : List (BitVec 64 × Nat)}
    {a : ProverAsm.Contract.Layout.BuildArgs} {m : MachineData} (F : ProverAsm.Contract.Prove.Handoff.Entry rt Sbuild σ tb off x pi img steps hold a m) (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest Sbuild σ tb off a m)
    (hu : PoolUninit m.dmem) (h2 : 2 ≤ n) (ht : TopologyAt n m.dmem) : NoPoolRun Ep rt Sbuild Si k tb off a n m := by
  have hE := fun d ↦ (hN.pool hSi B.pool B.df).hole d
  have cold : ∀ {T : Nat} {p wp : BitVec 64} {sc : Scratches}, PoolReady σ T p wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem → False := fun {T p wp sc} h ↦ by
    obtain rfl : T = n := ProverX64V3Clmul.Shim.PoolEntry.topologyAt_unique h.1.1 ht
    exact ready_not_uninit h h2 hu
  refine ⟨?_, fun t h6 ↦ ?_⟩
  · rcases progress_run_ends (fun _ ↦ hE) K F B hpow R with ⟨_, _, _, _, -, -, h, -⟩ | ⟨-, -, h⟩
    · obtain ⟨⟨-, -, -, -, h, -⟩, -⟩ := h
      exact (cold h).elim
    · exact h
  · have h8 : 8 ≤ Sbuild := by have := B.si; omega
    obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
    obtain ⟨ka, hka⟩ := K.alloc
    rcases F.dispatch with ⟨T, line, hT, ht', hc, ho⟩ | ⟨_, _, _, _, -, -, -, h, -⟩
    · obtain rfl : T = n := ProverX64V3Clmul.Shim.PoolEntry.topologyAt_unique ht' ht
      have W := F.coldStart h8 hpow R.link ht hc ho (R.window.warm_reads F) (R.window.tables_reads F) (R.window.layout_taken F) R.image
      have h := (coldCx_env_ends hE (Si := Si) W F.args.lanesHeld F.spanBound F.link (R.window.image_reads F hc.once ht h2) F.imageOffFrame hc hT B hcb K.fills hcs).calls (coldCx_fills_ends hE B K.fills) h6
        (coldCx_head B F.dispatcher hka hcs)
      exact (untie (.refl _) (h.mono fun _ ↦ Or.symm)).mono fun _ ⟨hx, hr⟩ ↦ hx.symm.imp_left (Or.imp (coldCall_untie hr) (warmCall_untie hr))
    · exact (cold h).elim

open ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff ProverAsm.Layout.X64.Build.S4 in
/-- A run with ends in more states `Ep` gives the one with ends in `Ep'`, where the ends inside the setup that the run from the start calls are in `Ep'`. -/
theorem NoPoolRun.ends {Ep Ep' : MachineState → Prop} {Si k n : Nat} {a : ProverAsm.Contract.Layout.BuildArgs} {m : MachineData} (h : NoPoolRun Ep rt Sbuild Si k tb off a n m)
    (hE : ∀ rt Si st, PoolStopInOf Ep rt Si tb off ⟨m, Host.addrOf (k + 118)⟩ st → PoolStopInOf Ep' rt Si tb off ⟨m, Host.addrOf (k + 118)⟩ st) : NoPoolRun Ep' rt Sbuild Si k tb off a n m := by
  have key : ∀ {rt e}, ColdEndStopOf Ep rt Si tb off ⟨m, Host.addrOf (k + 118)⟩ e → ColdEndStopOf Ep' rt Si tb off ⟨m, Host.addrOf (k + 118)⟩ e := fun h ↦ h.imp_right (hE _ _ _)
  refine ⟨h.1.mono fun _ h ↦ h.imp_right fun h ↦ h.imp_right fun ⟨a1, a2, Si', a3, a4⟩ ↦ ⟨a1, a2, Si', a3, hE _ _ _ a4⟩, fun t ht ↦ (h.2 t ht).mono fun _ h ↦ h.imp (Or.imp ?_ ?_) key⟩
  · rintro ⟨v, h1, h2, h3, σ, p, wp, sc, x, h4, h5, h6, h7, h8, h9⟩
    exact ⟨v, h1, h2, h3, σ, p, wp, sc, x, h4, h5, h6, h7, h8, h9.mono fun _ ↦ Or.imp_right key⟩
  · rintro ⟨v, h1, h2, h3, σ, T, p, wp, sc, x, h4, h5, h6, h7, h8, h9⟩
    exact ⟨v, h1, h2, h3, σ, T, p, wp, sc, x, h4, h5, h6, h7, h8, h9.mono fun _ ↦ Or.imp_right key⟩

/-- **The build with no pool at 118.** -/
theorem p05_buildNoPool : P05BuildNoPool rt tb off := fun _ _ _ _ _ _ _ K B hSi _ _ _ _ _ _ _ _ _ F hp R hu _ h2 ht ↦
  ⟨noPoolRun_of .wide K B hSi F hp R hu h2 ht, fun _ _ hC hr ↦ (noPoolRun_of hC.ends K B hSi F hp R hu h2 ht).ends fun _ _ _ ⟨σ, T, h⟩ ↦ ⟨σ, T, h.met hr⟩⟩

/-- **The dispatches of the callers.** -/
theorem p05_dispatch_fixed : P05DispatchFixed rt S tb cell off := fun _ ↦
  ⟨fun c _ ↦ ⟨@ProverX64V3Clmul.Execute.SegRun.Top.cold_setup_named _ (c := c) (tb := tb) (off := off) (Si := S), @ProverX64V3Clmul.Execute.SegRun.Top.seg_cold_named _ (c := c) (tb := tb) (off := off) (Si := S) (stop := AllocAbort) (hstop := allocAbort_ok)⟩,
    fun F _ _ _ ↦ @ProverX64V3Clmul.Pool.SegRun.seg_dispatch_in _ (F := F) (rt := rt) (stop := AllocAbort) (hst := allocAbort_ok), fun _ _ _ _ _ _ _ _ _ _ _ _ h ↦ ProverX64V3Clmul.Execute.SegRun.Launch.threads_two_of_launch h.pass.choose_spec.1,
    fun F _ _ _ ↦ @ProverX64V3Clmul.Pool.FinishCall.finish_to_append_abort _ (rt := rt) (F := F)⟩

/-- **The return of `RowSet::append`.** -/
theorem p05_appendReturn_fixed : P05AppendReturnFixed rt S Sw tb cell off := fun _ _ Sappend Sd C _ _ _ _ _ _ ↦
  @ProverX64V3Clmul.Trace.Append.Body.append_whole_in _ AllocAbort inferInstance rt Sappend Sw Sd (C := C)

/-- **P.05 with the changes holds**, for every runtime, stack and thread base. -/
theorem p05_fixed : P05Fixed rt S Sw tb cell off := fun a b c d ↦ by
  obtain ⟨h1, h2, h3, h4, -, -, -, -, h9, -⟩ := p05Rest a b c d
  exact ⟨h1, h2, h3, h4, p05_dispatch_fixed, fun _ ↦ p05_buildEntry_frozen, fun _ _ ↦ ProverX64V3Clmul.Shim.PoolEntry.buildColdSetup_tight, p05_freshPlacement_frozen rt S tb off, h9, p05_appendReturn_fixed, fun _ _ ↦ p05_tableFillReturn_fixed, fun _ _ ↦ p05_buildProgress_fixed, p05_buildNoPool⟩

end

end Frozen.P05

#guard_axioms Frozen.P05.p05_tableFillReturn_fixed
#guard_axioms Frozen.P05.p05_buildProgress_fixed
#guard_axioms Frozen.P05.p05_buildNoPool
#guard_axioms Frozen.P05.p05_fixed
