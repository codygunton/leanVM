module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Shim.ExecuteWithSecond
public import ProverX64V3Clmul.Execute.ExecOnce.ProveInOrder
public import ProverX64V3Clmul.Execute.SegRun.Top.SegFinish
public import ProverAsm.Contract.Prove.Handoff.ExecutionInCuts
import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverX64V3Clmul.Execute.ExecOnce.SecondThrough
import ProverX64V3Clmul.Execute.ExecOnce.OnceFinish
import ProverX64V3Clmul.Execute.ExecOnce.SeedStops
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# One run of Prove on one path, with each call of `execute_once`, `finish` and the fills in their places (x86-64)

`prove_inOrder` leaves three orders open: the second call of `execute_once` has no name, `finish`'s entry is not said to be before the return of the first call, and the fills are not said to be
between the build's cuts. **`prove_steps`** has these. From `cpu::prove`'s call the path goes on, *in this order*, through (`StepsOn`):

1. `execute_with`'s first call of `execute_once`, the call of `segments::run` at the program's seed, the launch of its first dispatch and the workers' join; or its epilogue, with no launch named
  on the path;
2. `finish`'s entry (3625) of this dispatch, or the epilogue where the model's segments or their merge fail (`FinishOr`);
3. the return of this call, with its postcondition;
4. if the result is `None`: `execute_with`'s second call of `execute_once`, with no segments; its call of `walk::<Mem>` from the seed with no stop; the walk's return; the return of the second call
  with its postcondition (`SecondOn`). The second call's precondition is for the runtime and the shared memory that the first call left (`OnceLeft`). If it is not `None`, the path goes on at 5;
5. `prove_execution`'s entry with the published run; 69; 118; the window (1856); the lanes' join (2009); the call and the return of each of the six fills; the end of the build (2656); the end of
  the trace's drop (2658) (`ExecutionIn`).

A stop ends the chain in the place of the next state. After the second call's return there is no stop before `prove_execution`'s entry.

**Not said.** That no such state came before the one that is named: so where the path names no launch, not that there was none; the later dispatches of `segments::run`. The fills' contracts in the chain are at the runtime that owns the hole's unmapped
bytes (`BuildInCuts`). `ExecutionIn` has also `BuildOn`, whose fills are at the process's runtime: that they are the chain's fills, the same states of the path, is not said.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (LegRead namedLeg firstLeg leg_first Runs OnPath Can SetupStops SetupStopIn SetupsEnd setupStops_ends)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinOn dispatch_onPath)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open ProverX64V3Clmul.Execute.SegRun.Top (FinishOr)
open scoped List

open ProverX64V3Clmul.Execute.SegRun.Top (JoinedCut GoesOn)
open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- The page counts that are at least the model's. -/
abbrev PagesFrom {Block : Type} (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)) (P : Nat) : Prop := e.mem.pages ≤ P

/-- **`prove_execution`'s entry `q` for the published run**, after the states `D`, and from it `ExecutionIn`. These are the clauses of `PublishedOn` with no stop. `N`: the page counts
that the run's memory may have. -/
def EntryOnOf [CallShape] [Host] (F : LegRead) (Ep : MachineState → Prop) (Lc : LayoutEnds) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  ∃ q, D ++ [q] <+ L ∧ ∃ (mx : MachineData) (P : Nat) (C : Callees (EntryTypes RunTrace Block)), q = ⟨mx, Host.addrOf cd⟩ ∧ N (serialExec (Block := Block) program y es) P ∧
    (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧
    AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho q ∧ TablesBuilt mx.dmem ∧
    ∃ σ1 ebl kbl cold T pool wp sc, ExecutionInOf F Ep Lc (OwnBlocks σ0 (Hm m0.dmem)) cold C (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp
      (tb + addrOf workerIdDtpoffLabel) tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl0 ebl kbl x.rho ex.memory Rp.steps mx L (D ++ [q])

/-- **`EntryOnOf` where each state is only named on the path, and the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev EntryOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  EntryOnOf namedLeg (PoolStops b tb off) LayoutCause Block PagesFrom b tb off cd Hm x Rp program y es bl0 σ0 m0 L D

/-- **After the return `r` of the first call, at `m`, with `None`, the last of `D`**: the second call of `execute_once` at `m2`, with its precondition for a run with no segments. The runtime `σ1` and
the shared memory `H1` of this precondition are those that the first call left: its postcondition holds for them (`OnceLeft`). Then its call `w` of `walk::<Mem>` (`WalkCall`: the seed, no stop); the walk's return `e` with its postcondition; the second call's return `r` with its own; then `EntryOn`. A
stop is possible only before `w` and inside the walk. -/
def SecondOnOf [CallShape] [Host] (F : LegRead) (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (Et Ep : MachineState → Prop) (Lc : LayoutEnds) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 m : MachineData) (r : MachineState) (L D : List MachineState) : Prop :=
  ∃ (m2 : MachineData) (σ1 : RtState) (H1 : BitVec 64 → Prop), D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] <+ L ∧
    OnceLeft (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data σ1 H1 ∧
    ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 callRepr b.rt (S + segRunFrame + frameSize) σ1 H1 x program bl0 false m2 ∧
    ∃ w, F L (WayStopOf md Et Ep b tb off) (D ++ [⟨m2, Kraken.label! executeOnceLabel⟩]) w ∧ (WayStopOf md Et Ep b tb off w ∨ (w.pc = Host.addrOf ke ∧ retOf w.data = Host.addrOf (k + 1250)) ∧
      ∃ (K : WalkMem.MemWalkKit) (σ : RtState) (bl : List Region) (t : Option Hints.GPowHdr), K.Held = rowsHeld.Held ∧
        WalkCall K b.rt (S + 2448) σ (onePlan program) x.prog (firstState x program) [] .never bl t w ∧
        ∃ e, F L AllocAbort (D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w]) e ∧ (AllocAbort e ∨ (e.pc = retOf w.data ∧ rspOf e.data = rspOf w.data + 8#64 ∧
            WalkMem.WalkMemPost K b.rt (S + 2448) σ (onePlan program) x.prog (firstState x program) [] .never bl w.data e.data) ∧
          ∃ r, D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [e] ++ [r] <+ L ∧ (r.pc = retOf m2 ∧ rspOf r.data = rspOf m2 + 8#64 ∧
              ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) b.rt (S + segRunFrame + frameSize) σ1 H1 program false m2 r.data) ∧
            EntryOnOf F Ep Lc Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L (D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [e] ++ [r])))

/-- **`SecondOnOf` where each state is only named on the path, and the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev SecondOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 m : MachineData) (r : MachineState) (L D : List MachineState) : Prop :=
  SecondOnOf namedLeg .any (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause Block PagesFrom b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m r L D

/-- **From a state in the first call of `execute_once` at `m`, the last of `D`**: this call's return `r` with its postcondition. The first word of its result, at the call's `rdi`, is `2 ^ 64 - 1` for
`None`: then `SecondOn`; for each other result `EntryOn`. -/
def ReturnedOnOf [CallShape] [Host] (F : LegRead) (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (Et Ep : MachineState → Prop) (Lc : LayoutEnds) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 m : MachineData) (L D : List MachineState) : Prop :=
  ∃ r, F L (WayStopOf md Et Ep b tb off) D r ∧ (WayStopOf md Et Ep b tb off r ∨ (r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
      ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data) ∧
    ((fieldOf r.data.dmem (reg m .rdi) 0 ≠ 2 ^ 64 - 1 ∧ EntryOnOf F Ep Lc Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L (D ++ [r])) ∨
      fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1 ∧ SecondOnOf F md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m r L (D ++ [r])))

/-- **`ReturnedOnOf` where each state is only named on the path, and the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ReturnedOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 m : MachineData) (L D : List MachineState) : Prop :=
  ReturnedOnOf namedLeg .any (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause Block PagesFrom b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D

/-- **From `cpu::prove`'s call at `m0`, the last of `D`, on the path `L`**, in this order: the first call of `execute_once` at `m`, the call `c` of `segments::run` at the seed, the launch `u` of
its first dispatch and the workers' join `j`, `finish`'s entry `f` for that dispatch (`FinishOr`), and `ReturnedOn`; or `segments::run`'s epilogue `u`, with no launch
named on the path, and `ReturnedOn`. That there was no launch before `u` is not said. -/
def StepsOnOf [CallShape] [Host] (W Et Ep : MachineState → Prop) (Lc : LayoutEnds) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  ∃ (m : MachineData) (bl : List HeapBlock), D ++ [⟨m, Kraken.label! executeOnceLabel⟩] <+ L ∧ OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m ∧
    SeedOnOf Et Ep b tb off S k ks ke x program σ0 true m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) ∧ ReturnOnOf .any W Et Ep Block b tb off S Hm program y es σ0 m0 true m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) ∧
    ∃ q, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] <+ L ∧ (WayStopOf .any Et Ep b tb off q ∨ ∃ c, RunCall b.rt tb off S ks x program m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧
      ∃ u, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] ++ [u] <+ L ∧ (WayStopOf .any Et Ep b tb off u ∨
        (AtRet c u ∧ ReturnedOnOf namedLeg .any Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] ++ [u])) ∨
        ∃ s t yp p n, LoopBy s ∧ AtLaunch c s t yp p n u ∧ ∃ j, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] ++ [u] ++ [j] <+ L ∧ (WayStopOf .any Et Ep b tb off j ∨
          ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ ∃ f, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] ++ [u] ++ [j] ++ [f] <+ L ∧ (WayStopOf .any Et Ep b tb off f ∨
            FinishOr c' s t yp p n f ∧ ReturnedOnOf namedLeg .any Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] ++ [u] ++ [j] ++ [f])))))

/-- **`StepsOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev StepsOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  StepsOnOf (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause Block PagesFrom b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D

/-- **From Prove's entry `b`, the last of `D`, on the path `L`**, for the statement's execution `ex` on the input and its replay `Rp`: `start`'s return, or one of its stops `Sp`; then `cpu::prove`'s
call at `m0` on the `program` that `start` made, or Prove's return with an error of the input (`ReturnK`). There: what the call has (`AtProve`, `PublishStart`), the executor's
image (`ExecLoaded`), `TABLES` built, the caller's blocks (`EntryBlocks`), and the program's serial run `y`, `es`. From it, for this one program and this one run, `StepsOn`. -/
def ProveStepsOf [CallShape] [Host] (W Et Ep : MachineState → Prop) (Lc : LayoutEnds) {Block : Type} (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop) (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ∃ r, D ++ [r] <+ L ∧ (Sp r ∨ StartReturned callRepr b tb x r ∧
    ∃ q, D ++ [r] ++ [q] <+ L ∧ (ReturnK C₀ b tb x q ∨ ∃ (m0 : MachineData) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock)
        (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit),
      q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 ∧
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off ∧ TablesBuilt m0.dmem ∧
      EntryBlocks b H (Hm m0.dmem) σ0 m0 ∧ SerialRun x program m1 y es ∧
      StepsOnOf W Et Ep Lc Block N b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L (D ++ [r] ++ [q])))

/-- **`ProveStepsOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ProveSteps [CallShape] [Host] {Block : Type} (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ProveStepsOf (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause PagesFrom Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D

end

public section

section
variable [Kraken.Labels] {Block : Type} {N N' : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {V : ExecVocab} {R : EntryImage.OnceRel RunTrace Block} {rt : Runtime} {S : Nat} {σ σ' : RtState} {H H' : BitVec 64 → Prop}
  {program : ProverAsm.Model.Shim.Program} {seg : Bool} {m m' : MachineData}

/-- `execute_once`'s postcondition for more page counts. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ExecuteOncePost.pagesTo (h : ExecuteOncePost V R (pagedReprOf Block N) rt S σ H program seg m m') (hN : ∀ e P, N e P → N' e P) :
    ExecuteOncePost V R (pagedReprOf Block N') rt S σ H program seg m m' := by
  obtain ⟨σ', H', hS, o, ks, ebl, kbl, hR, hv, hO, hs, ht⟩ := h
  refine ⟨σ', H', hS, o, ks, ebl, kbl, hR, hv, hO, ?_, ht⟩
  rcases o with e | ⟨_ | e⟩
  · exact hs
  · exact hs
  · exact ⟨hs.1, hs.2.1, hs.2.2.imp fun P h ↦ ⟨hN e P h.1, h.2⟩⟩

theorem _root_.ProverX64V3Clmul.Shim.ExecuteWith.OnceLeft.pagesTo (h : OnceLeft V R (pagedReprOf Block N) rt S σ H program seg m m' σ' H') (hN : ∀ e P, N e P → N' e P) :
    OnceLeft V R (pagedReprOf Block N') rt S σ H program seg m m' σ' H' := by
  obtain ⟨hS, o, ks, ebl, kbl, hR, hv, hO, hs, ht⟩ := h
  refine ⟨hS, o, ks, ebl, kbl, hR, hv, hO, ?_, ht⟩
  rcases o with e | ⟨_ | e⟩
  · exact hs
  · exact hs
  · exact ⟨hs.1, hs.2.1, hs.2.2.imp fun P h ↦ ⟨hN e P h.1, h.2⟩⟩

end

section
variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off cd S k ke : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState}
  {m0 m : MachineData} {L D : List MachineState}

theorem EntryOnOf.first [CallShape] {Ep : MachineState → Prop} {Lc : LayoutEnds} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (h : EntryOnOf namedLeg Ep Lc Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L D) : EntryOnOf firstLeg Ep Lc Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L D := by
  obtain ⟨q, hq, mx, P, C, a1, a2, a3, a4, a5, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩ := h
  exact ⟨q, hq, mx, P, C, a1, a2, a3, a4, a5, σ1, ebl, kbl, cold, T, pool, wp, sc, ExecutionInOf.first h⟩

theorem SecondOnOf.first [CallShape] {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Et Ep : MachineState → Prop} {Lc : LayoutEnds} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {r : MachineState} (h : SecondOnOf namedLeg md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m r L D) :
    SecondOnOf firstLeg md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m r L D := by
  obtain ⟨m2, σ1, H1, a1, a2, a3, h⟩ := h
  refine ⟨m2, σ1, H1, a1, a2, a3, leg_first h fun w h ↦ ?_⟩
  obtain ⟨b1, K, σ, bl, t, b2, b3, h⟩ := h
  refine ⟨b1, K, σ, bl, t, b2, b3, leg_first h fun e h ↦ ?_⟩
  obtain ⟨d1, r, d2, d3, h⟩ := h
  exact ⟨d1, r, d2, d3, EntryOnOf.first h⟩

/-- **From the first call of `execute_once` to the end, with each leg up to its first stop.** -/
theorem ReturnedOnOf.first [CallShape] {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Et Ep : MachineState → Prop} {Lc : LayoutEnds} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (h : ReturnedOnOf namedLeg md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) :
    ReturnedOnOf firstLeg md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D :=
  leg_first h fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.imp (fun h ↦ ⟨h.1, EntryOnOf.first h.2⟩) fun h ↦ ⟨h.1, SecondOnOf.first h.2⟩⟩

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_steps_of_ends` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_steps_of_causes {Sp : MachineState → Prop} {W Et Ep : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hPg : ∀ e P, PagesOf e P → N e P)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off)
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
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveStepsOf W Et Ep Lc N Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2', c3⟩ := execCode_of_listPlaced hl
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
  refine Can.path (P := fun L ↦ ProveStepsOf W Et Ep Lc N Sp C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) (.next (entry_started I.hyp I.image hp hstart L.path I.hole I.ready.random I.live fun q hq hx ↦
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
  have once := once_ends hW hEt hEp (Block := Block) hpl hks hkm c1 c2' c3 hs hld a1 hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ (fun _ ↦ hN)
  -- the stops of `execute_once`'s way, in the run from Prove's entry
  let G (st : MachineState) : Prop := WayStopOf .any Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st
  have gone : ∀ {st : MachineState}, G st → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st → WayStopOf .any Et Ep b tb off st := fun h hr ↦ h.resolve_right fun hn ↦ hn hr
  -- the return of the first call, and after it `prove_execution`'s entry
  have hso := publish_through_second (N := PagesOf) hcp hcw hs a3' a4.2 (e := serialExec (Block := Block) program y es) (ks := ⟨y.2.2.toList⟩) (So := S + segRunFrame + frameSize) hlib.1 (by omega) (by omega)
  refine Can.mono (P := fun L ↦ StepsOnOf W Et Ep Lc Block N b tb off cd S k ks ke (callMem tb M t) x Rp program y es bl0 σ0 m0 L ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩])) ?_
    fun _ hL h ↦ ⟨r, (List.sublist_append_left _ _).trans hL, .inr ⟨hr, _, hL, .inr ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, hs, hld, a4.2, a9, hser, h⟩⟩⟩
  refine .next hso fun st' ⟨w, hw, hc, _, hgo⟩ _ r2 ↦ ?_
  obtain ⟨m, pc⟩ := st'
  obtain rfl : pc = Kraken.label! executeOnceLabel := hc.pc
  obtain ⟨p1, p2⟩ := (hc.own hw hρ a2 ⟨tabled_start hs.shared.1, hs.shared.2⟩ a3.inputs a3.hole (fun q hq ↦ a3.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr)
    (V := publishVocab tb off σ0 m0 m0.dmem) (Z := callMine b.S m0) (Sc := b.S - 1024) (So := S + segRunFrame + frameSize) (by omega) (by omega)).own hLw
  have A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl0 true m := ⟨a1, a3', hr0, hs, hld, a4.2, p1, p2, r2⟩
  refine ((seed_onPath_ends (fun _ ↦ hN) hl hm hpl hks hke L B hge h1 h2 h3 I hv hser A).and ((Can.next (once σ0 (callMem tb M t m0.dmem) program bl0 true m
    { p1 with prog := ProverAsm.Model.End.programAt_only.2 ⟨p1.prog, rfl⟩, inputs := p1.inputs })
    (P := fun L ↦ ReturnOnOf .any W Et Ep Block b tb off S (callMem tb M t) program y es σ0 m0 true m L
      ([] ++ [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩])) fun e he k0 k1 ↦ .pure fun _ hL ↦ ⟨e, hL, ?_⟩).and ?_)).mono
      fun _ hL ⟨j1, j2, j3⟩ ↦ ⟨m, bl0, hL, A, j1, j2, j3⟩
  · rcases he with he | he
    · exact .inr he
    · exact .inl (he.resolve_right fun hn ↦ hn (k0.trans k1))
  -- from `prove_execution`'s entry
  have enter : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st ↦ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), PagesOf (serialExec (Block := Block) program y es) P ∧
        (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧ AtExecutionWith (OwnBlocks σ0 (callMem tb M t m0.dmem)) C (runRepr Block) b.rt tb
          (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho st ∧ TablesBuilt st.data.dmem) a →
      Can ⟨b.m0, Host.addrOf b.k⟩ C a (fun L ↦ EntryOnOf namedLeg Ep Lc Block N b tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0 L (C ++ [a])) := fun h ↦ by
    refine .next h fun e ⟨C, P, hP, hC, e1, e2⟩ _ _ ↦ ?_
    obtain ⟨mx, pc⟩ := e
    obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨σ1, _, _, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := execution_inCuts_causes hLc (fun _ ↦ hN.hole B.df (Nat.le_add_right _ 8) (pool_at_build B)) (b0 := ⟨b.m0, Host.addrOf b.k⟩)
      K L E B hv (runsProg_of_serial hv a1 hser hex Rp hparts hP.1 (hC _ _ _)) hA e1 e2
    obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he
    exact hrun.mono fun _ hL h ↦ ⟨_, hL, mx, P, C, rfl, hPg _ _ hP, hC, e1, e2, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩
  -- the stops of a call of `execute_once`
  have hset : SetupStops G (b.rt.withBudget b.rt.budget) tb off := setupStops_ends hN (fun _ h _ ↦ .inl (.inl h.1)) fun _ h ↦ .inr h
  have key := envLookup_once hvar hget hge hs B.contracts h1 h3
  -- from a state after which each run comes to the return
  have back : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) σ0 (callMem tb M t m0.dmem) program true
          m st'.data) ∨ G st') a →
      Can ⟨b.m0, Host.addrOf b.k⟩ C a (fun L ↦ ReturnedOnOf namedLeg .any Et Ep Lc Block N b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L (C ++ [a])) := fun h ↦ by
    refine .next h fun r he k0 k1 ↦ ?_
    rcases he with he | he
    swap
    · exact .pure fun _ hL ↦ ⟨r, hL, .inl (gone he (k0.trans k1))⟩
    obtain ⟨σ1, H1, hleft⟩ := id he.2.2
    by_cases hnone : fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1
    swap
    · refine (enter ((hgo r he.1 he.2.1 σ1 H1 hleft).mono fun st h ↦ ?_)).mono fun _ hL h ↦ ⟨r, hL, .inr ⟨⟨he.1, he.2.1, he.2.2.pagesTo hPg⟩, .inl ⟨hnone, h⟩⟩⟩
      exact h.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hnone
    -- the second call
    refine Can.mono ?_ fun _ hL h ↦ ⟨r, hL, .inr ⟨⟨he.1, he.2.1, he.2.2.pagesTo hPg⟩, .inr ⟨hnone, h⟩⟩⟩
    refine .next (hgo r he.1 he.2.1 σ1 H1 hleft) fun c2 hc2 _ _ ↦ ?_
    obtain ⟨-, g1, g2, g3⟩ := hc2.resolve_left fun h ↦ h.1 hnone
    obtain ⟨m2, pc⟩ := c2
    obtain rfl : pc = Kraken.label! executeOnceLabel := g1
    replace g2 : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 shimRepr b.rt (S + segRunFrame + frameSize) σ1 H1 x program bl0
      false m2 := { g2 with prog := (ProverAsm.Model.End.programAt_only.1 g2.prog).1, inputs := g2.inputs }
    refine Can.mono ?_ fun _ hL h ↦ ⟨m2, σ1, H1, hL, ProverX64V3Clmul.Shim.ExecuteWith.OnceLeft.pagesTo hleft hPg, g2, h⟩
    refine .next (second_through (Block := Block) (Stp := G) (Cs := AllocAbort) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl c1 c2' hs hld a1 hv hser B.contracts B.df
      key h1 h2 h3 (fun _ h ↦ .inl (.inl (.inl h.1))) (fun _ h ↦ h) allocAbort_ok (fun _ ↦ hset) g2) fun w hw k0 k1 ↦ ?_
    rcases hw with hw | ⟨-, w1, w2, KW, σw, bl', tw, w3, w4, w5⟩
    · exact .pure fun _ hL ↦ ⟨w, hL, .inl (gone hw (k0.trans k1))⟩
    replace w1 : w.pc = Host.addrOf ke := w1.trans (hke.label (j := 0) ExecuteMem.entry_at)
    refine Can.mono ?_ fun _ hL h ↦ ⟨w, hL, .inr ⟨⟨w1, w2⟩, KW, σw, bl', tw, w3, w4, h⟩⟩
    refine .next w4.returns fun e he _ _ ↦ ?_
    rcases he with he | he
    · exact .pure fun _ hL ↦ ⟨e, hL, .inl he⟩
    refine Can.mono ?_ fun _ hL h ↦ ⟨e, hL, .inr ⟨he, h⟩⟩
    refine .next (w5 e he.1 he.2.1 he.2.2) fun r2 hr2 _ _ ↦ ?_
    exact (enter (g3 r2 hr2.1 hr2.2.1 hr2.2.2)).mono fun _ hL h ↦ ⟨r2, hL, ⟨hr2.1, hr2.2.1, hr2.2.2.pagesTo hPg⟩, h⟩
  have way := once_finish (Block := Block) (Stp := G) (Cs := AllocAbort) (ks := ks) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl hkm c1 c2' c3 hks hs hld a1 hv hser B.contracts B.df
    key h1 h2 h3 (fun _ h ↦ .inl (.inl (.inl h.1))) (fun _ h ↦ h) allocAbort_ok hset (fun _ h ↦ .inl (.inl h)) p1
  refine .next way fun q hq k0 k1 ↦ ?_
  rcases hq with hq | ⟨c, hcall, hqe, hthr⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (gone hq (k0.trans k1))⟩
  replace hcall : RunCall b.rt tb off S ks x program m c := hcall
  refine Can.mono ?_ fun _ hL h ↦ ⟨q, hL, .inr ⟨c, hcall, hqe, h⟩⟩
  refine .next hthr fun u hu k0 k1 ↦ ?_
  rcases hu with hu | ⟨hu, h⟩ | ⟨s, t1, yp, p, n, hb, hu, h⟩
  · exact .pure fun _ hL ↦ ⟨u, hL, .inl (gone hu (k0.trans k1))⟩
  · exact (back h).mono fun _ hL h ↦ ⟨u, hL, .inr (.inl ⟨hu, h⟩)⟩
  refine Can.mono ?_ fun _ hL h ↦ ⟨u, hL, .inr (.inr ⟨s, t1, yp, p, n, hb, hu, h⟩)⟩
  refine .next h fun j hj k0 k1 ↦ ?_
  rcases hj with hj | ⟨c', hc', hj, h⟩
  · exact .pure fun _ hL ↦ ⟨j, hL, .inl (gone hj (k0.trans k1))⟩
  refine Can.mono ?_ fun _ hL h ↦ ⟨j, hL, .inr ⟨c', hc', hj, h⟩⟩
  refine .next h fun f hf k0 k1 ↦ ?_
  rcases hf with hf | ⟨hf, h⟩
  · exact .pure fun _ hL ↦ ⟨f, hL, .inl (gone hf (k0.trans k1))⟩
  · exact (back h).mono fun _ hL h ↦ ⟨f, hL, .inr ⟨hf, h⟩⟩

/-- **`prove_inOrder_of`, with the second call of `execute_once`, `finish`'s entry and the fills in their places** (`StepsOn`). The premises are those of `prove_inOrder_of`. The two setups end in `Et` and `Ep` only (`hN`); `W`: any set with the stop entries and these ends. `N`: page counts
that have `PagesOf`. -/
theorem prove_steps_of_ends {Sp : MachineState → Prop} {W Et Ep : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (hPg : ∀ e P, PagesOf e P → N e P)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off)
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
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveStepsOf W Et Ep LayoutCause N Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_steps_of_causes hasAlloc_cause hPg hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`prove_inOrder_of`, with the second call of `execute_once`, `finish`'s entry and the fills in their places** (`StepsOn`). The premises are those of `prove_inOrder_of`. -/
theorem prove_steps_of {Sp : MachineState → Prop}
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
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveSteps Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_steps_of_ends (N := PagesFrom) (fun _ _ h ↦ h.1) StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool .wide hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **One run of Prove, step by step.** `prove_steps_of` with `start`'s contract in the form that is proved, whose only stop is a failed allocation (`StartEnds AllocAbort`). -/
theorem prove_steps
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
      ProveSteps AllocAbort C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_steps_of hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **The same at the first call of a process**, which has no pool. The premises are those of `prove_inOrder_first`. -/
theorem prove_steps_first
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
      ProveSteps AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none)
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)
        [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_steps hl hm hp hcd hpl hks hke L E hlk (execOnlyAt_first hI) B hge h1 h2 h3
    (EntryImage.legalCall_first hp hg (hI.mono proveAll_sub_entry) hP I) ((execOnlyAt_first hI).first_off proveImage_statics hI.loader.scratch) hv hρ hstart hex Rp hparts

end

#guard_axioms ReturnedOnOf.first
#guard_axioms prove_steps_of
#guard_axioms prove_steps
#guard_axioms prove_steps_first

end ProverX64V3Clmul.Execute.ExecOnce
