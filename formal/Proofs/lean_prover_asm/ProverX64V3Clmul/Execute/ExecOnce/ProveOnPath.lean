module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Runtime.OnEach
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.ProveFirst
public import ProverX64V3Clmul.Execute.ExecOnce.SerialWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.DispatchOnPath
public import ProverX64V3Clmul.Execute.SegRun.Top.LimitStops
public import ProverAsm.Contract.Prove.Handoff.ExecutionOnPath
public import ProverAsm.Contract.Prove.StartedToCall
public import ProverX64V3Clmul.Shim.StartK.OrStop
import ProverX64V3Clmul.Execute.ExecOnce.SeedStops
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# One run of Prove, from its entry to the end of its build, on one path (x86-64)

Our theorems on the run of Prove each start at its entry, or at a state that one of them names. Alone they do not say that there is one run of which all hold. **`prove_onPath`**: each run
from the entry of a legal call comes to a state `st` for which there is one path `L` from the entry to `st` on which all of them hold. Its states, by the state from which each is reached:

- the entry: `start`'s return; then `cpu::prove`'s call `m0` (`ProveOn`);
- `m0`: the first call of `execute_once`, at `m` (`FirstOnceOn`), and `prove_execution`'s entry with the published run (`PublishedOn`);
- `m`: the seed at the interpreter's call (`SeedOn`), the first call and return of the serial walk (`WalkOn`), and with segments the first launch, the join, `finish`'s entry (`PassOn`, `JoinOn`); and `execute_once`'s return (`ReturnOn`);
- `prove_execution`'s entry: 69, 118, and from there 1856, 2009, 2656 and 2658, the six fills in their order, and the pool after the build (`ExecutionOn`).

In each definition `D` lists the states before, the last of them the one from which the clause starts, and `D ++ [q] <+ L` says that the path went through `D` in this order, then `q`.

**An end** is in the place of the next state: a stop ends its own clause only. The path itself goes on, so that the other clauses hold.

**Not in the statement**: "first" is in the names only: no clause says that no such state came before. The pool and the runtime's state are chosen again at each cut; the input, the program, the
serial run and the build's arguments are the same objects. An end in one clause and a later cut in another can stand on one path (`ProveInOrder.whole`, in `WholePath.lean`: not if no state is a stop).

**Not said**: the order of two states that start at the same one. For `execute_once`'s call, seed, launch, join and return and `prove_execution`'s entry `prove_inOrder` (`ProveInOrder.lean`) gives it. The first walk
against the launch, and the fills against 1856, 2009 and 2656, have no order here or there.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs OnPath Can CanIn ChainKind SetupStops SetupStopIn SetupStopOf SetupsEnd setupStops_ends)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinOn dispatch_onPath dispatch_onPath_in)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open scoped List

@[expose] public section

/-- **From the call `c` of `segments::run`, the last of `D`, on the path `L`**: the launch `u` of its first dispatch, the pass from `s`, then the join and `finish` (`JoinOn`); or its epilogue
with no launch named on the path; or a failed allocation. -/
def PassOnOf [Host] (Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (c : SegRun.Top.Ctx) (L D : List MachineState) : Prop :=
  ∃ u, D ++ [u] <+ L ∧ (AtRet c u ∨ AllocAbort u ∨ ∃ s t yp p n Sc, LoopBy s ∧ b.rt.budget + 6128 ≤ Sc ∧ AtLaunch c s t yp p n u ∧
    JoinOn ClaimStop (PoolStopOf Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩) off Sc c s t yp p n u L (D ++ [u]))

/-- **`PassOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev PassOn [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (c : SegRun.Top.Ctx) (L D : List MachineState) : Prop :=
  PassOnOf (PoolStops b tb off) b tb off c L D

/-- **From the interpreter's call, the last of `D`, on the path `L`**: the first call `w` of `walk::<Mem>` in that call of `execute_once` (the clauses of `AtFirstWalk`), and its return `r` with its
postcondition, or a failed allocation. -/
def WalkOn [Host] (rt : Runtime) (S k ks ke : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (seg : Bool) (L D : List MachineState) : Prop :=
  ∃ w, D ++ [w] <+ L ∧ w.pc = Host.addrOf ke ∧ retOf w.data = Host.addrOf (if seg then ks + 56 else k + 1250) ∧
    ∃ (K : WalkMem.MemWalkKit) (σ : RtState) (bl : List Region) (t : Option Hints.GPowHdr), K.Held = rowsHeld.Held ∧
      WalkCall K rt (if seg then S else S + 2448) σ (onePlan program) x.prog (firstState x program) [] (if seg then .first else .never) bl t w ∧
      ∃ r, D ++ [w] ++ [r] <+ L ∧ WalkDone K rt (if seg then S else S + 2448) σ (onePlan program) x.prog (firstState x program) [] (if seg then .first else .never) bl w.data r

/-- **From the call of `execute_once` at `m`, the last of `D`, on the path `L`**: the interpreter's call `q` at the seed of the program's run: that of `walk::<Mem>` without segments, or that of
`segments::run`, with `PassOn`; from both, `WalkOn`. Or a failed allocation, or a stop inside a setup, with no pool at Prove's entry. -/
def SeedOnOf [CallShape] [Host] (Et Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState)
    (seg : Bool) (m : MachineData) (L D : List MachineState) : Prop :=
  ∃ q, D ++ [q] <+ L ∧ ((AllocAbort q ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q) ∨
    (seg = false ∧ SerialSeed b.rt S k ks ke x program σ0 m q ∧ WalkOn b.rt S k ks ke x program false L (D ++ [q])) ∨
    (seg = true ∧ ∃ c, RunCall b.rt tb off S ks x program m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧ PassOnOf Ep b tb off c L (D ++ [q]) ∧ WalkOn b.rt S k ks ke x program true L (D ++ [q])))

/-- **`SeedOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev SeedOn [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState)
    (seg : Bool) (m : MachineData) (L D : List MachineState) : Prop :=
  SeedOnOf (TopologyInitEnd AtStop) (PoolStops b tb off) b tb off S k ks ke x program σ0 seg m L D

/-- **The stops of `execute_once`** in the run from Prove's entry (`once_tied_on`). `md`: how much is said of one in `segments::run`. -/
def RunOnceStopOf [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (W Et Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ md.Stops (SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩) st

/-- **`RunOnceStopOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev RunOnceStop [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  RunOnceStopOf .any (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) b tb off S σ0 m0 st

/-- **From the call of `execute_once` at `m`, the last of `D`, on the path `L`**: its return `r`, with its postcondition for the program's serial run `y`, `es`: with segments that run or
`None`, without them that run. Or one of its stops. -/
def ReturnOnOf [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (W Et Ep : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (Hm : DataMem → BitVec 64 → Prop) (program : ProverAsm.Model.Shim.Program)
    (y : WalkState GPow) (es : List Emit) (σ0 : RtState) (m0 : MachineData) (seg : Bool) (m : MachineData) (L D : List MachineState) : Prop :=
  ∃ r, D ++ [r] <+ L ∧ (RunOnceStopOf md W Et Ep b tb off S σ0 m0 r ∨ (r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
    ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program seg m r.data))

/-- **`ReturnOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ReturnOn [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (Hm : DataMem → BitVec 64 → Prop) (program : ProverAsm.Model.Shim.Program)
    (y : WalkState GPow) (es : List Emit) (σ0 : RtState) (m0 : MachineData) (seg : Bool) (m : MachineData) (L D : List MachineState) : Prop :=
  ReturnOnOf .any (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) Block b tb off S Hm program y es σ0 m0 seg m L D

/-- **From `cpu::prove`'s call at `m0`, the last of `D`, on the path `L`**: a call of `execute_once` at `m`, with what holds there (`OwnOnce`), and from it `SeedOn` and `ReturnOn`. The run
surely reaches it. -/
def FirstOnceOnOf [CallShape] [Host] (W Et Ep : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData) (L D : List MachineState) : Prop :=
  ∃ (m : MachineData) (bl : List HeapBlock) (seg : Bool), D ++ [⟨m, Kraken.label! executeOnceLabel⟩] <+ L ∧ OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl seg m ∧
    SeedOnOf Et Ep b tb off S k ks ke x program σ0 seg m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) ∧
    ReturnOnOf .any W Et Ep Block b tb off S Hm program y es σ0 m0 seg m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩])

/-- **`FirstOnceOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev FirstOnceOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData) (L D : List MachineState) : Prop :=
  FirstOnceOnOf (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) Block b tb off S k ks ke Hm x program y es bl0 σ0 m0 L D

/-- **From `cpu::prove`'s call at `m0`, the last of `D`, on the path `L`**: `prove_execution`'s entry at `mx`, for callees `C` that return the program's serial run `y`, `es` with `P` pages of
memory, and from it `ExecutionOn` for that run. The blocks that no call shares are there, and at 118, as at `m0` (`OwnBlocks`). Or a stop inside a call of `execute_once` (`InOnce`). -/
def PublishedOnOf [CallShape] [Host] (W Et Ep : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  ∃ q, D ++ [q] <+ L ∧
    ((RunOnceStopOf .any W Et Ep b tb off S σ0 m0 q ∧ InOnceOf W (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt
        (S + segRunFrame + frameSize) x (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 ⟨b.m0, Host.addrOf b.k⟩ q) ∨
      ∃ (mx : MachineData) (P : Nat) (C : Callees (EntryTypes RunTrace Block)), q = ⟨mx, Host.addrOf cd⟩ ∧ y.1.pages ≤ P ∧
        (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧
        AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho q ∧ TablesBuilt mx.dmem ∧
        ∃ σ1 ebl kbl cold T pool wp sc, ExecutionOnOf Ep (OwnBlocks σ0 (Hm m0.dmem)) cold C (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x
          program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl0 ebl kbl x.rho ex.memory Rp.steps mx L (D ++ [q]))

/-- **`PublishedOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev PublishedOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  PublishedOnOf (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) Block b tb cell off cd S Hm x Rp program y es bl0 σ0 m0 L D

/-- **From Prove's entry `b`, the last of `D`, on the path `L`**, for the statement's execution `ex` on the input and its replay `Rp`: `start`'s return, or one of its stops `Sp`; then `cpu::prove`'s
call at `m0` on the `program` that `start` made, or Prove's return with an error of the input (`ReturnK`). There: what the call has (`AtProve`, `PublishStart`), the executor's
image (`ExecLoaded`), `TABLES` built, the caller's blocks (`EntryBlocks`), and the program's serial run `y`, `es`. From it, for this one program and this one run: `FirstOnceOn` and `PublishedOn`. -/
def ProveOnOf [CallShape] [Host] (W Et Ep : MachineState → Prop) {Block : Type} (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ∃ r, D ++ [r] <+ L ∧ (Sp r ∨ StartReturned callRepr b tb x r ∧
    ∃ q, D ++ [r] ++ [q] <+ L ∧ (ReturnK C₀ b tb x q ∨ ∃ (m0 : MachineData) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock)
        (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit),
      q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 ∧
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off ∧ TablesBuilt m0.dmem ∧
      EntryBlocks b H (Hm m0.dmem) σ0 m0 ∧ SerialRun x program m1 y es ∧
      FirstOnceOnOf W Et Ep Block b tb off S k ks ke Hm x program y es bl0 σ0 m0 L (D ++ [r] ++ [q]) ∧ PublishedOnOf W Et Ep Block b tb cell off cd S Hm x Rp program y es bl0 σ0 m0 L (D ++ [r] ++ [q])))

/-- **`ProveOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ProveOn [CallShape] [Host] {Block : Type} (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ProveOnOf (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **From the interpreter's call the first walk and its return, on one path.** `h`: what holds at that call (`seed_heap`). The steps are those of `prove_to_walk`. -/
theorem walk_onPath_in [CallShape] {μ : ChainKind} (hl : ListPlaced) (hke : Placed ExecuteMem.code ke) (hks : Placed SegmentsRun.code ks) {So : Nat} (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 r : RtState}
    {m0 m : MachineData} {seg : Bool} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es) {Hm : DataMem → BitVec 64 → Prop}
    (A : OwnOnce b tb off So Hm x program bl0 σ0 m0 bl seg m) {W G : BitVec 64 → Prop} {T : Nat} {t' : Option Hints.GPowHdr} {wb : List HeapBlock} {q b0 : MachineState} {C : List MachineState}
    (h : EndAtOf b.rt (callOf b.rt (S + segRunFrame) σ0 program m) wb (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) W
      (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G S T r t' q.data R bl ∧
        TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams q.data) S T k ke ks seg r t' q) :
    CanIn μ b0 C q (fun L ↦ WalkOn b.rt S k ks ke x program seg L (C ++ [q])) := by
  obtain ⟨-, c2, -⟩ := execCode_of_listPlaced hl
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : drainFrame = 128 := rfl
  have le : Kraken.label! ExecuteMem.entryLabel = Host.addrOf ke := hke.label (j := 0) ExecuteMem.entry_at
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := A.loaded.align (by decide +kernel)
  have W : ∀ {K : WalkMem.MemWalkKit} {Sx : Nat}, b.rt.budget + 3344 ≤ Sx → WalkMem.WalkMemSpecIn K b.rt Sx := fun hx ↦
    WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) B.contracts hal' (by
      rw [List.map_map]
      exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact c2.walk b hb) hx
  -- from the walk's call to its return
  have fin : ∀ {D : List MachineState} {w : MachineState}, AtFirstWalk b.rt S k ks ke x program seg w →
      CanIn μ b0 D w (fun L ↦ ∀ D', D' <+ D → WalkOn b.rt S k ks ke x program seg L D') := fun {D w} ⟨a1, a2, K, σ, bl2, t2, a3, a4⟩ ↦
    .next a4.returns fun e he _ _ ↦ .pure fun _ hL D' hD ↦ ⟨w, ((hD.append (.refl _)).trans (List.sublist_append_left _ _)).trans hL, a1, a2, K, σ, bl2, t2, a3, a4, e,
      ((hD.append (.refl _)).append (.refl _)).trans hL, he⟩
  obtain ⟨-, hpw, pb, bl', -, he⟩ := h
  obtain ⟨d, pc⟩ := q
  have at_ : Eventually (step1 Host.exe) (AtFirstWalk b.rt S k ks ke x program seg) ⟨d, pc⟩ := by
    cases seg with
    | false =>
      obtain ⟨hpc, hret, -, hw⟩ := he
      obtain rfl : pc = Host.addrOf ke := hpc
      have hc := serial_walk (W (by omega)) hser (.refl _) .never hw
      rw [le] at hc
      refine .done _ ⟨rfl, hret, _, r, bl', t', ?_, hc⟩
      rfl
    | true =>
      obtain ⟨hpc, -, hw, hsh⟩ := he
      obtain rfl : pc = Host.addrOf ks := hpc
      have pools : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
        intro q hq
        simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> exact A.loaded.align (by decide +kernel)
      refine (SegRun.Top.Serial.segRun_walk hks pools B.contracts.1 (by omega) (by omega) (hw (fun _ ↦ False) fun _ h ↦ h.elim) hsh.1 hpw).mono fun st' ⟨hpc, hret, σ, hw⟩ ↦ ?_
      obtain ⟨d', pc⟩ := st'
      obtain rfl : pc = Kraken.label! ExecuteMem.entryLabel := hpc
      have hc := serial_walk (W (by omega)) hser (.refl _) .first hw
      refine ⟨le, hret, _, σ, bl', t', ?_, hc⟩
      rfl
  exact .next at_ fun w hw _ _ ↦ (fin hw).mono fun _ _ h ↦ h _ (.refl _)

/-- `walk_onPath_in` for some path (`Can`). -/
theorem walk_onPath [CallShape] (hl : ListPlaced) (hke : Placed ExecuteMem.code ke) (hks : Placed SegmentsRun.code ks) {So : Nat} (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 r : RtState}
    {m0 m : MachineData} {seg : Bool} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es) {Hm : DataMem → BitVec 64 → Prop}
    (A : OwnOnce b tb off So Hm x program bl0 σ0 m0 bl seg m) {W G : BitVec 64 → Prop} {T : Nat} {t' : Option Hints.GPowHdr} {wb : List HeapBlock} {q b0 : MachineState} {C : List MachineState}
    (h : EndAtOf b.rt (callOf b.rt (S + segRunFrame) σ0 program m) wb (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) W
      (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G S T r t' q.data R bl ∧
        TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams q.data) S T k ke ks seg r t' q) :
    Can b0 C q (fun L ↦ WalkOn b.rt S k ks ke x program seg L (C ++ [q])) :=
  walk_onPath_in (μ := .path) hl hke hks B h1 h3 hser A h

/-- **`seed_onPath`, where the two setups end in `Et` and `Ep` only** (`hN`). -/
theorem seed_onPath_ends_in {μ : ChainKind} {Et Ep : MachineState → Prop} (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off) (hl : ListPlaced) (hm : MorePlaced) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ProverAsm.Statement.ValidInput x) {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 : RtState}
    {m0 m : MachineData} {seg : Bool} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es)
    (A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl seg m) {C : List MachineState} :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ C ⟨m, Kraken.label! executeOnceLabel⟩ (fun L ↦ SeedOnOf Et Ep b tb off S k ks ke x program σ0 seg m L (C ++ [⟨m, Kraken.label! executeOnceLabel⟩])) := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, -, ⟨_, hvar⟩, ⟨_, hget⟩⟩ := execFns_of_listPlaced hl hm
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  have hlock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel
  have hnw : NoWrap (addrOf envLockLabel) 12 := (I.image.imageLink L.path).link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hlock, rfl⟩))
  have henv : EnvLookupSite b.rt (S + segRunFrame) off := .of_getenv hvar hget hge hlib0.1 (by omega) hnw
  have hk : Kraken.label! executeOnceLabel = Host.addrOf k := hpl.label (j := 0) rfl
  have hs : PublishStart (b.rt.withBudget b.rt.budget) tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := A.start
  let G (st : MachineState) : Prop := AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st
  obtain ⟨Gw, hGw, wb, hw, seed⟩ := seed_heap (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := AllocAbort)
    (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke c1 hs A.loaded A.built A.made hv
    hser.frame B.contracts B.df henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok
    ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends (hN (Classical.byContradiction fun hn ↦ A.warm hn hu)) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨Classical.byContradiction fun hn ↦ A.warm hn hu, h⟩⟩ A.pre
  rw [← hk] at seed
  refine .next seed fun q hq r0 r1 ↦ ?_
  rcases hq with hq | ⟨T, r, t', hq⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (hq.resolve_right fun hn ↦ hn (r0.trans r1))⟩
  cases seg with
  | false => exact (walk_onPath_in hl hke hks B h1 h3 hser A hq).mono fun _ hL h ↦ ⟨q, hL, .inr (.inl ⟨rfl, ⟨wb, T, r, t', hw, hq⟩, h⟩)⟩
  | true =>
    have walk := walk_onPath_in (μ := μ) (b0 := ⟨b.m0, Host.addrOf b.k⟩) (C := C ++ [⟨m, Kraken.label! executeOnceLabel⟩]) hl hke hks B h1 h3 hser A hq
    obtain ⟨c, hc, rfl, hcold, hcut⟩ := call_cuts (rt := b.rt) (Sl := b.rt.budget)
      (Stop := fun st ↦ (JoinStop st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hks c2 c3 A.loaded A.made hv hser
      B.contracts B.df h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun hu ↦ setupStops_ends (hN (Classical.byContradiction fun hn ↦ A.warm hn hu)) (fun _ h _ ↦ .inl (.inl h.1)) fun _ h ↦ .inr h) hGw r1 hq
    replace hc : RunCall b.rt tb off S ks x program m c := hc
    refine (CanIn.and (P := fun L ↦ PassOnOf Ep b tb off c L (C ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩])) ?_ walk).mono fun _ hL h ↦
      ⟨_, hL, .inr (.inr ⟨rfl, c, hc, rfl, h⟩)⟩
    refine .next hcut fun u hu _ _ ↦ ?_
    rcases hu with hu | hu | ⟨s, t1, yp, p, n, hb, hu, -⟩
    · exact .pure fun _ hL ↦ ⟨u, hL, .inl hu⟩
    · exact .pure fun _ hL ↦ ⟨u, hL, .inr (.inl hu)⟩
    obtain ⟨Sc', L1, F⟩ := hc.libs
    exact (dispatch_onPath_in (Setup := fun st ↦ PoolStopOf Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) L1 F hb (fun hw Si hS h ↦ by
        rw [hc.rt] at hS
        rw [hc.rt, hc.tls] at h ⊢
        exact poolInit_tied (hN (Classical.byContradiction fun hn ↦ A.warm hn (hcold hw))) B.df hS h) (fun _ ↦ claimStop_of) (fun _ hr h ↦ h.resolve_right fun hn ↦ hn hr) hu).mono fun _ hL h ↦
      ⟨u, hL, .inr (.inr ⟨s, t1, yp, p, n, Sc', hb, hc.rt ▸ F.claimRoom, hu, h⟩)⟩

/-- `seed_onPath_ends_in` for some path (`Can`). -/
theorem seed_onPath_ends {Et Ep : MachineState → Prop} (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off) (hl : ListPlaced) (hm : MorePlaced) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ProverAsm.Statement.ValidInput x) {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 : RtState}
    {m0 m : MachineData} {seg : Bool} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es)
    (A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl seg m) {C : List MachineState} :
    Can ⟨b.m0, Host.addrOf b.k⟩ C ⟨m, Kraken.label! executeOnceLabel⟩ (fun L ↦ SeedOnOf Et Ep b tb off S k ks ke x program σ0 seg m L (C ++ [⟨m, Kraken.label! executeOnceLabel⟩])) :=
  seed_onPath_ends_in (μ := .path) hN hl hm hpl hks hke L B hge h1 h2 h3 I hv hser A

/-- **From a call of `execute_once` the seed and the first dispatch, on one path.** The steps are those of `prove_to_segcuts` and `prove_to_segjoin`. -/
theorem seed_onPath_in {μ : ChainKind} (hl : ListPlaced) (hm : MorePlaced) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ProverAsm.Statement.ValidInput x) {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 : RtState}
    {m0 m : MachineData} {seg : Bool} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es)
    (A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl seg m) {C : List MachineState} :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ C ⟨m, Kraken.label! executeOnceLabel⟩ (fun L ↦ SeedOn b tb off S k ks ke x program σ0 seg m L (C ++ [⟨m, Kraken.label! executeOnceLabel⟩])) :=
  seed_onPath_ends_in (fun _ ↦ .wide) hl hm hpl hks hke L B hge h1 h2 h3 I hv hser A

/-- `seed_onPath_in` for some path (`Can`). -/
theorem seed_onPath (hl : ListPlaced) (hm : MorePlaced) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ProverAsm.Statement.ValidInput x) {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 : RtState}
    {m0 m : MachineData} {seg : Bool} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es)
    (A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl seg m) {C : List MachineState} :
    Can ⟨b.m0, Host.addrOf b.k⟩ C ⟨m, Kraken.label! executeOnceLabel⟩ (fun L ↦ SeedOn b tb off S k ks ke x program σ0 seg m L (C ++ [⟨m, Kraken.label! executeOnceLabel⟩])) :=
  seed_onPath_in (μ := .path) hl hm hpl hks hke L B hge h1 h2 h3 I hv hser A

/-- **`prove_onPath_of`, where the two setups end in `Et` and `Ep` only** (`hN`). `W`: any set with the stop entries and these ends. -/
theorem prove_onPath_ends {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off) {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveOnOf W Et Ep Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := fun PR ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) PR hkd hkh hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  refine Can.path (P := fun L ↦ ProveOnOf W Et Ep Sp C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) (.next (entry_started I.hyp I.image hp hstart L.path I.hole I.ready.random I.live fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun r hr _ _ ↦ ?_)
  rcases hr with hr | hr
  swap
  · exact .pure fun _ hL ↦ ⟨r, hL, .inl hr⟩
  replace hr : StartReturned shimRepr b tb x r := hr
  -- `start` returns the witness in blocks that `owned` names
  refine .next (started_to_cpu_prove (C := C₀) (G := fun PR l ↦ ∃ Lw : List HeapBlock, PR = owned Lw ∧ ∀ c ∈ Lw, c ∈ l) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl
    I.inputHole I.apart hp I.keys I.inputMapped (fun _ _ _ _ h ha ↦ by
      obtain ⟨Lw, h1, h2⟩ := startPost_owned h ha
      exact ⟨owned Lw, hdrop _, ⟨Lw, rfl, h1⟩, h2⟩) I.live hlib'.2.2.2.2.2.2.2.2.1 hr) fun q hq r0 r1 ↦ ?_
  rcases hq with ⟨hpc, _, σ0, program, bl0, ⟨Lw, rfl, hLw⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | hq
  swap
  · exact .pure fun _ hL ↦ ⟨r, (List.sublist_append_left _ _).trans hL, .inr ⟨hr, q, hL, .inl hq⟩⟩
  obtain ⟨m0, pc⟩ := q
  obtain rfl : pc = Kraken.label! cpuProveLabel := hpc
  have a2' := cpuPre_owned a2
  have a3' : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) b.S σ0 program bl0 m0 := { a3 with inputs := inputsOff_owned a3.inputs }
  have hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := publish_start a2' a3' a7 hρ L.path
  have hld := ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3
  have hA : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0 := ⟨a1, a2', a3', callerPlaces_of I.hyp.toEntryBase a6 a5⟩
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv a1 hex
  have hr0 := r0.trans r1
  have once := once_ends hW hEt hEp (Block := Block) hpl hks hkm c1 c2 c3 hs hld a1 hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ (fun _ ↦ hN)
  -- the first call of `execute_once`
  have first : Can ⟨b.m0, Host.addrOf b.k⟩ ([] ++ [⟨b.m0, Host.addrOf b.k⟩] ++ [r]) ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ FirstOnceOnOf W Et Ep Block b tb off S k ks ke (callMem tb M t) x program y es bl0 σ0 m0
      L ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩])) := by
    refine .next (once_of_prove (V := publishVocab tb off σ0 m0 m0.dmem) (Sc := b.S - 1024) (So := S + segRunFrame + frameSize) hcp hcw hρ a2 ⟨tabled_start hs.shared.1, hs.shared.2⟩ a3.inputs
      a3.hole (fun q hq ↦ a3.live q (.inl hq)) hlib.1 (by omega) (by omega)) fun st' ⟨h0, bl, seg, hpre⟩ _ r2 ↦ ?_
    obtain ⟨p1, p2⟩ := hpre.own hLw
    obtain ⟨m, pc⟩ := st'
    obtain rfl : pc = _ := h0
    have A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl seg m := ⟨a1, a3', hr0, hs, hld, a4.2, p1, p2, r2⟩
    refine ((seed_onPath_ends (fun _ ↦ hN) hl hm hpl hks hke L B hge h1 h2 h3 I hv hser A).and (P' := fun L ↦ ReturnOnOf .any W Et Ep Block b tb off S (callMem tb M t) program y es σ0 m0 seg m L
      ([] ++ [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩])) ?_).mono fun _ hL ⟨j1, j2⟩ ↦ ⟨m, bl, seg, hL, A, j1, j2⟩
    refine .next (once σ0 (callMem tb M t m0.dmem) program bl seg m { p1 with prog := ProverAsm.Model.End.programAt_only.2 ⟨p1.prog, rfl⟩, inputs := p1.inputs }) fun e he k0 k1 ↦ .pure fun _ hL ↦ ⟨e, hL, ?_⟩
    rcases he with he | he
    · exact .inr he
    · exact .inl (he.resolve_right fun hn ↦ hn (k0.trans k1))
  -- `prove_execution`'s entry
  have published : Can ⟨b.m0, Host.addrOf b.k⟩ ([] ++ [⟨b.m0, Host.addrOf b.k⟩] ++ [r]) ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ PublishedOnOf W Et Ep Block b tb (tb + addrOf workerIdDtpoffLabel) off cd S
      (callMem tb M t) x Rp program y es bl0 σ0 m0 L ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩])) := by
    refine .next (publish_to_execution_blocks hcp hcw hs a3' a4.2 (once_inside_of (G := RunOnceStopOf .any W Et Ep b tb off S σ0 m0) (fun st h ↦ h.elim
      (fun h ↦ hW st (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1)) fun h ↦ h.elim (·.ends.elim (hEt st) (hEp st)) fun h ↦ hW st (joinStop_ok.1 _ h.1)) once) hlib.1 (by omega) (by omega)) fun e he k0 k1 ↦ ?_
    rcases he with ⟨C, P, hP, hC, e1, e2⟩ | he
    swap
    · exact .pure fun _ hL ↦ ⟨e, hL, .inl (he.resolve_right fun hn ↦ hn (k0.trans k1))⟩
    obtain ⟨mx, pc⟩ := e
    obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨σ1, _, _, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := execution_onPath_ends (fun _ ↦ hN.hole B.df (Nat.le_add_right _ 8) (pool_at_build B)) (b0 := ⟨b.m0, Host.addrOf b.k⟩) (C0 := [] ++ [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩])
      K L E B hv (runsProg_of_serial hv a1 hser hex Rp hparts hP (hC _ _ _)) hA e1 e2
    obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he
    exact hrun.mono fun _ hL h ↦ ⟨_, hL, .inr ⟨mx, P, C, rfl, hP, hC, e1, e2, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩⟩
  exact (first.and published).mono fun _ hL ⟨j1, j2⟩ ↦ ⟨r, (List.sublist_append_left _ _).trans hL, .inr ⟨hr, _, hL, .inr ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, hs, hld, a4.2, a9, hser, j1, j2⟩⟩⟩

/-- **One run of Prove on one path, for any set `Sp` of stops of `start`** (the main form is `prove_onPath`). A legal call of Prove, first or later, on an input for which the statement's executor halts: each run from its entry comes to a state `st`, and there is a path
from the entry to `st` through states `l` on which `ProveOn` holds. The premises are those of `prove_published`, with the places of the interpreter's code. -/
theorem prove_onPath_of {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveOn Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_onPath_ends StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool .wide hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **One run of Prove on one path**: `prove_onPath_of` with `start`'s contract in the form that is proved, whose only stop is a failed allocation (`StartEnds AllocAbort`). -/
theorem prove_onPath
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveOn AllocAbort C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_onPath_of hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **The same at the first call of a process**, which has no pool. The premises are those of `prove_published_first`, with the places of the interpreter's code. -/
theorem prove_onPath_first
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x (InMem R b.m0.dmem))
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveOn AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none)
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)
        [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_onPath hl hm hp hcd hpl hks hke L E hlk (execOnlyAt_first hI) B hge h1 h2 h3
    (EntryImage.legalCall_first hp hg (hI.mono proveAll_sub_entry) hP I) ((execOnlyAt_first hI).first_off proveImage_statics hI.loader.scratch) hv hρ hstart hex Rp hparts

end

#guard_axioms walk_onPath
#guard_axioms walk_onPath_in
#guard_axioms seed_onPath
#guard_axioms seed_onPath_in
#guard_axioms prove_onPath_ends
#guard_axioms prove_onPath_of
#guard_axioms prove_onPath
#guard_axioms prove_onPath_first

end ProverX64V3Clmul.Execute.ExecOnce
