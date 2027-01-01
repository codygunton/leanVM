import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteWith
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellHashMap
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellVec
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecErrorResult
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecErrorResult2
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecutionExecution
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure02
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure03
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldHashMap
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldInsert
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMemMem
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteOnceClosure3Closure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteOnceClosure3Closure02
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteOnceClosure3Closure03
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteOnceClosure3Vec
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanPlan
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanShim
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure02
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunShim
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
import Bridge.ProverX64V3Clmul.Code.Execute.FinishClosure2Closure0
import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss
import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew
import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowGPow
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowShim
import Bridge.ProverX64V3Clmul.Code.Execute.HintsIndexIndex
import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert
import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
import Bridge.ProverX64V3Clmul.Code.Execute.KeccakKeccakInput
import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
import Bridge.ProverX64V3Clmul.Code.Execute.MemConflict
import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
import Bridge.ProverX64V3Clmul.Code.Execute.MemLink
import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread
import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentClosure17
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentLink
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentOver
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentSpread
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsEventGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsFixupGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne2
import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure02
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure03
import Bridge.ProverX64V3Clmul.Code.Execute.TraceSrowGrowOne
import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
import Bridge.ProverX64V3Clmul.Code.Isa.ProgramGPow
import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
import Bridge.ProverX64V3Clmul.Code.Runtime.EnvVarInner
import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0
import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
import ProverX64V3Clmul.Execute.SegRun.Top.FinDrops
import ProverX64V3Clmul.Execute.ExecOnce.EnvSteps
import ProverX64V3Clmul.Runtime.SetupStopDef
import ProverX64V3Clmul.Shim.CpuProveCuts
import ProverX64V3Clmul.Shim.ProgramNew.Contract
import ProverX64V3Clmul.Shim.ProveExec.RunRepr
import ProverAsm.Contract.Bus.LayoutDrop
import ProverAsm.Contract.Prove.RunRows
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Contract.Prove.TableShared
import ProverAsm.Commit.X64.Absorb.CodePlaced
import ProverAsm.Contract.Prove.TranscriptInit
import ProverAsm.Model.End.Replay
import ProverAsm.Model.Execute.EmitMatch
import ProverAsm.Model.Segments.SegEmits
import ProverX64V3Clmul.Shim.P08.AppendTarget
import ProverX64V3Clmul.Shim.P08.FrozenDefs

/-!
# The publication of the execution: the fixed text (x86-64)

**`Frozen.P08.P08ExecutionPublication`** is the fixed text of the publication, word for word, with each definition that it reads. The text of the append after a nonempty `finish`, `P08AppendCountFixup`, is on this tree without its premise `DfKept`, which its proof does not use, and for any stop set in the place of `AtStop`, else in the same words, and it is proved
(`Wave0.p08AppendCountFixup`, `Deployment.P08.Target.p08AppendCountFixup_holds`): `append_holds` says it here.

**Word for word**, but for these names, which this tree gives another meaning. The text here has the older meaning under the name on the right (`FrozenDefs.lean`):

| in the fixed text | here |
| --- | --- |
| `runRepr` | `Frozen.P08.runRepr` |
| `EntryImage.ImageHere`, `EntryImage.readyVocab` | `Frozen.P08.ImageHere`, `Frozen.P08.readyVocab` |
| `PoolPlaces` | `EntryImage.PoolPlacesFrozen` |
| `a.At` | `Frozen.P08.BuildArgs.At a` |

`Program`, `PublishedRun` and `Before` are not private here. All other definitions below the text have the same words on the tree `eb503720c4` that the text was written on.

This file states the text. What is proved of it is in `FrozenPublicationOf.lean`.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (PoolReady ScratchPre Regions RegionsApart)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Pool.FinishCall
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage (proveImage)

/-- The text of the append after a nonempty `finish` is on this tree without the premise `DfKept` and for any stop set in the place of `AtStop`, else in the same words, and it holds. -/
theorem append_holds [Host] : Deployment.P08.Target.p08AppendCountFixup := Deployment.P08.Target.p08AppendCountFixup_holds

abbrev Program := ProverAsm.Model.Shim.Program
abbrev PublishedRun := ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)

/-- The serial walk of the planned input, from the seed to its end `y`, with the instructions `es`: the expected result of each route of the executor. -/
def Completed (x : Input) (program : Program) (y : WalkState GPow) (es : List Emit) : Prop :=
  let d := program.decoded
  let plan := (ProverAsm.Model.Execute.planNew (d.compiled d.hints) d.witness).1
  let input := (x.input.word0, x.input.word1)
  plan.mainFrame < ProverAsm.Model.Execute.maxCells ∧ ProverAsm.Model.Execute.givenTwice d.witness = false ∧
  ∃ m, ProverAsm.Model.Segments.startMem GPow plan input = .ok m ∧
    let initial : WalkState GPow := (m, ProverAsm.Model.Segments.run0 plan, #[])
    ProverAsm.Model.Segments.Walk (ProverAsm.Model.Segments.execInterp plan) .never initial (.ok (false, y)) ∧
    ProverAsm.Model.Segments.WalkRows (ProverAsm.Model.Segments.execInterp plan)
      (ProverAsm.Model.Segments.memEmit plan x.prog) .never initial es

/-- The execution of the serial walk. `counts` is the exclusive bound of the exponents in `execute_once`, not the span of the build's power table. -/
def publishedRun (program : Program) (y : WalkState GPow) (es : List Emit) : PublishedRun :=
  let n := program.decoded.prog.length
  let e := ProverAsm.Model.Segments.toExecution y
  let bcs := Array.ofFn (n := n) fun i ↦ y.2.1.bytecodeCount i.val
  let rows := (ProverAsm.Model.Trace.record es
    ⟨RowSet.new, Array.replicate n 0, Array.replicate e.mem.len 0⟩).rows.toTables
  ⟨e.mem, e.cycles, e.memUsed, e.unconstrainedReads.toList,
    ⟨rows, bcs, 1 + max (bcs.foldl max 0) y.1.counts⟩⟩

section
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier

/-- The loop of the statement's executor and the statement's replay take the same steps. -/
def ReplayParts (prog : LeanIsaProgram) (pi : PublicInput) (adv : Exec.Advice)
    (t : Execution prog) (steps : Array Step) : Prop :=
  ∀ C sm parts, Exec.Ctx.of prog adv = .ok C →
    ((Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind (·.put 1 pi.word1)) = .ok sm →
    ProverAsm.Model.Execute.loopParts C Exec.maxSteps
      ⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ = .ok parts →
    List.Forall₂ (fun p st ↦ ProverAsm.Model.Execute.PartFacts prog C
      (powIndex t.logMemorySize) t.memory p.1 p.2 st) parts steps.toList

end

/-- The rows of the run are those of the replay of the statement's execution, and `layout_of` reads its sizes. -/
def ReplayRows [Kraken.Labels] (x : Input) (layout : MachineData) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop :=
  ValidInput x → ∀ specRun : LeanVM.Semantics.Execution x.prog, x.execution = .ok specRun →
    ∀ replay : ProverAsm.Model.End.ReplayFacts x.prog x.input specRun,
      ReplayParts x.prog x.input x.adv specRun replay.steps →
      ProverAsm.Contract.Prove.RunRows x.prog specRun.memory replay.steps a ∧
        let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
        loc.progLen layout = 2 ^ x.prog.logSize ∧ loc.memLen layout = 2 ^ specRun.logMemorySize ∧
          loc.rows layout = ProverAsm.Contract.Prove.rowCounts x.prog specRun.memory replay.steps

/-- **The run comes to `post`, and no state before that is at an address of `exits`, at a stop entry or at an entry of a failed allocation.** -/
def Before [Host] (exits : List Int64) (post : MachineState → Prop) (src : MachineState) : Prop :=
  Eventually (fun st next ↦ st.pc ∉ exits ∧ ¬ AtStop st ∧
    ¬ ProverAsm.Statement.AtAllocFailure st ∧ step1 Host.exe st next) post src

/-- The run `e` at `ea` and the lanes `ks` at `va`, in live blocks that are apart. -/
def ExecutionPacket [Kraken.Labels] (rt : Runtime) (σ : RtState) (ea va : BitVec 64)
    (e : PublishedRun) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
    (d : DataMem) : Prop :=
  (runRepr Unit).execAt d ea e ebl ∧ (runRepr Unit).vecAt d va ks kbl ∧
    NoWrap ea 296 ∧ NoWrap va 24 ∧
    RtAt rt σ d ∧ BlocksLive σ d (ebl ++ kbl) ∧ Disjoint (ebl ++ kbl)

/-- The bytes of the program's IV and of the public input. -/
def buildSeedRegions (pub : BitVec 64) (d : MachineData) : List Region :=
  [(off (ProverAsm.Contract.Layout.proveBuildLoc.program d) 184, 32), (pub, 48)]

/-- The program's blocks and the constructor's g-power buffers. -/
def buildHeldBlocks [Kraken.Labels] (bl : List HeapBlock) (d : DataMem) : List HeapBlock :=
  bl ++ gPowBlocks d

/-- What the build reads, drops and leaves alone at 118 is live, apart, and off the image, the pool and the stack. -/
def BuildAdmissionFrame [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (tb : BitVec 64) (tlsOff : Nat) (pub : BitVec 64) (program : Program)
    (bl : List HeapBlock) (a : ProverAsm.Contract.Layout.BuildArgs) (d : MachineData) : Prop :=
  let loc := ProverAsm.Contract.Layout.proveBuildLoc
  let reads := ProverAsm.Contract.Layout.buildReads loc d
  let drop := a.taken ++ ProverAsm.Contract.Layout.traceBlocks d.dmem (off (loc.exec d) 56)
  let layoutHeap := ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks a.layout d.dmem (loc.layout d)
  let held := buildHeldBlocks bl d.dmem
  let seed := buildSeedRegions pub d
  let frame := (rspOf d, 2888)
  let stack := (rspOf d - BitVec.ofNat 64 S, S + 2888)
  let protectedRegions := [stack] ++ reads ++ drop ++ layoutHeap ++ held ++ seed
  ImageHere proveImage S σ tb tlsOff d ∧ σ.tls 0 = tb ∧
  RegionsApart (ProverAsm.Contract.Prove.EntryImage.imageRegions proveImage tb) [stack] ∧
  StackOffLive σ stack.1 (S + 8) ∧
  ProverAsm.Runtime.WordAt d.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
  GPowTablesAt σ d.dmem ∧ (∃ T < 2 ^ 64, TopologyAt T d.dmem) ∧
  shimRepr.programAt d.dmem (loc.program d) program bl ∧
  ProverAsm.Contract.Layout.vecBlock d.dmem (loc.program d) 48 ∈ held ∧
  (∀ b ∈ drop ++ layoutHeap ++ held, b ∈ σ.live) ∧
  RegionsApart held drop ∧ RegionsApart [frame] (reads ++ drop) ∧
  Regions σ d S (reads ++ drop) ∧
  (∀ r ∈ seed, NoWrap r.1 r.2) ∧
  RegionsApart seed (proveImage.writable ++ proveImage.cells tb) ∧
  (∀ q, InRegions seed q → ¬ σ.own q ∧ ¬ scratchRet d S q ∧ ¬ InRange frame.1 frame.2 q ∧
    (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)) ∧
  ((∃ line, ProverAsm.Contract.Prove.EntryImage.ColdAt proveImage rt σ tb tlsOff line d ∧
      RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line] protectedRegions) ∨
    ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ T < 2 ^ 64 ∧
      PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc d.dmem ∧
      (2 ≤ T → ProverAsm.Contract.Prove.EntryImage.PoolPlacesFrozen σ T pool wp
        (tb + addrOf workerIdDtpoffLabel) sc d.dmem) ∧
      ScratchPre T sc protectedRegions ∧
      ProverAsm.Contract.Layout.BlocksOffPool σ pool wp T sc.tbs d.dmem protectedRegions)

/-- The build's inputs at 118 are the published run, its rows and the layout that `layout_of` returned. -/
def BuildExecutionInputs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (tb : BitVec 64) (tlsOff : Nat) (pub : BitVec 64) (x : Input) (program : Program) (bl : List HeapBlock)
    (prog : Array ProverAsm.Model.Witness.Tables.Op) (e : PublishedRun)
    (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
    (L : ProverAsm.Model.Layout.LayoutRs) (layout d : MachineData) : Prop :=
  let loc := ProverAsm.Contract.Layout.proveBuildLoc
  ExecutionPacket rt σ (loc.exec d) (loc.blocks d) e ks ebl kbl d.dmem ∧
  ∃ a : ProverAsm.Contract.Layout.BuildArgs,
    BuildArgs.At a loc d d.dmem ∧ a.layout = L ∧
    (∀ d', (∀ q, a.inputs q → d'.get? q = d.dmem.get? q) → BuildArgs.At a loc d d') ∧
    ProverAsm.Contract.Layout.LayoutOff loc a d ∧
    (∀ q, a.inputs q → ¬ σ.own q ∧ ¬ scratchRet d S q ∧
      (InRange (rspOf d) loc.frameBytes q → InRange (loc.layout d) 208 q)) ∧
    BuildAdmissionFrame rt S σ tb tlsOff pub program bl a d ∧
    ReplayRows x layout a ∧
    a.prog = prog ∧ a.mem = imageOf e.mem ∧ a.trace = e.trace.rows ∧
    a.bytecodeCount = e.trace.bytecodeCount ∧ a.counts = e.trace.counts ∧
    a.cycles = e.cycles ∧ a.memUsed = e.memUsed ∧ a.blocks = ks.lanes.toArray ∧
    a.bytecodeCount.size = a.prog.size ∧
    a.run.span = max (max e.memUsed prog.size) e.trace.counts ∧ a.run.span < 2 ^ 60 ∧
    ProverAsm.Contract.Layout.CountsBelowSpan a ∧ ProverAsm.Contract.Layout.BytecodeCountsBelow a

/-- The bodies below the four placed functions that the text names. -/
def PublicationCalleesPlaced [Host] : Prop :=
  ProverAsm.Commit.X64.Absorb.CodePlaced
    [Execute.ExecuteOnceClosure3Closure0.code, Execute.ExecuteOnceClosure3Closure02.code,
      Execute.ExecuteOnceClosure3Closure03.code, Execute.ExecuteOnceClosure3Vec.code,
      Execute.ExecutePlanClosure0.code, Execute.ExecutePlanNext.code, Execute.ExecutePlanPlan.code,
      Execute.ExecutePlanShim.code, Execute.GPowNew.code, Execute.GPowExtend.code,
      Execute.GPowFind.code, Execute.GPowLogMiss.code, Execute.HintsBoundedDlog.code,
      Execute.HintsGPowClosure0.code, Execute.HintsGPowClosure02.code, Execute.HintsGPowGPow.code,
      Execute.HintsGPowShim.code, Execute.HintsIndexIndex.code, Execute.IndexInsert.code, Execute.IndexNew.code,
      Field.F64Inv.code, Field.Gf264Frobenius.code, Isa.ProgramGPow.code,
      Execute.ExecuteMem.code, Execute.ExecuteMem2.code, Execute.MemGrow.code, Execute.MemLink.code,
      Execute.MemConflict.code, Execute.MemSpread.code, Execute.MemClosure20.code,
      Execute.ExecuteCellClosure0.code, Execute.ExecuteCellGrowOne.code, Execute.ExecuteCellHashMap.code,
      Execute.ExecuteFoldClosure0.code, Execute.ExecuteFoldClosure02.code, Execute.ExecuteFoldClosure03.code,
      Execute.ExecuteFoldHashMap.code, Execute.ExecuteFoldInsert.code, Execute.ExecuteWalkNext.code, Execute.StreamPop.code,
      Execute.KeccakKeccakInput.code, Execute.KeccakPlaceValue.code, Keccak.Keccak256KeccakF.code,
      Execute.SegmentsRun.code, Execute.PredictionArgs.code, Execute.PredictionOwn.code,
      Execute.ExecuteRunClosure0.code, Execute.ExecuteRunClosure02.code, Execute.ExecuteRunShim.code,
      Execute.SegmentsSegment.code, Execute.SegmentsSegment2.code,
      Execute.SegmentClosure17.code, Execute.SegmentLink.code, Execute.SegmentOver.code, Execute.SegmentSpread.code,
      Execute.SegmentsEventGrowOne.code, Execute.SegmentsFixupGrowOne.code, Execute.FinishClosure2Closure0.code,
      Execute.RowSetAppend.code, Execute.TraceRowsClosure0.code, Execute.TraceRowsClosure02.code,
      Execute.TraceRowsClosure03.code, Execute.TraceDrowGrowOne.code, Execute.TraceDrowGrowOne2.code,
      Execute.TraceKrowGrowOne.code, Execute.TraceKrowPushMut.code, Execute.TraceSrowGrowOne.code,
      Execute.ExecErrorNew.code, Execute.ExecuteExecErrorResult.code, Execute.ExecuteExecErrorResult2.code,
      Execute.ExecuteExecutionExecution.code, Execute.ExecuteMemMem.code, Execute.ExecuteCellVec.code,
      DropGlue.RunVec2.oCode, DropGlue.RowSet.rsCode, DropGlue.Seg.sCode, Execute.TraceRowSetRowSet.code,
      Runtime.FinishGrowCore.code, Runtime.ReserveCore.code, Runtime.GrowOneVerifier.code,
      Std.AllocGlobal.code, Std.RawVecGrowOne2.code, Std.RawVecGrowOne7.code,
      Runtime.EnvVarInner.code, Runtime.Getenv0.code, Isa.OnceCall.code,
      Pool.ParallelDrain.code, Pool.ParallelPoolClosure0.code, Pool.TopologyTopologyClosure0.code]

/-- The stacks: `S` below the call of `cpu::prove`, `Sr` for the library, `Si` for the setups, `Sd` for `drain`, `Sl` for `layout_of`. -/
structure PublicationStack (rt : Runtime) (S Sr Sd Si Sl : Nat) : Prop where
  runtimeBudget : rt.budget ≤ Sr
  serial : Sr + 1024 + 672 + 13176 ≤ S
  setup : Si + 1024 + 672 + 13176 ≤ S
  drain : Sd + drainFrame + 1024 + 672 + 13176 ≤ S
  worker : Sr + 2096 + 2800 + 3168 ≤ Sd
  layout : Sl + 3968 ≤ S

/-- The lookup of `DBG_PROF` in `execute_once` finds nothing. -/
def PublicationEnvLookup [Host] (rt : Runtime) (Sr tlsOff : Nat) : Prop :=
  ∀ (c : Execute.ExecOnce.Call) σ' bl, c.rt = rt → Sr + 512 ≤ c.S →
    Spec (Kraken.label! Execute.ExecOnce.envInnerLabel)
      (fun d ↦ Execute.ExecOnce.EnvCallPre c σ' bl d ∧
        ProverAsm.Contract.Prove.EntryImage.FileAt proveImage d.dmem ∧
        ProverAsm.Contract.Prove.EntryImage.LoaderAt proveImage tlsOff d ∧
        BytesAt d.dmem (addrOf Execute.ExecOnce.profKeyLabel) [68, 66, 71, 95, 80, 82, 79, 70] ∧
        ProverAsm.Runtime.WordAt d.dmem (addrOf envLockLabel) 4 0)
      (Execute.ExecOnce.EnvCallPost c σ')

/-- The contracts of the library, of the setups and of `drain`.
It is a record: its premise `DfKept` is false of a process with glibc, so the text says nothing of one, and nothing may be built on it. -/
structure PublicationCalls [Host] (rt : Runtime) (Sr Sd Si : Nat) (tb : BitVec 64) (tlsOff : Nat) : Prop where
  df : DfKept
  malloc : MallocSpec rt Sr
  calloc : CallocSpec rt Sr
  realloc : ReallocSpec rt Sr
  free : FreeSpec rt Sr
  memcpy : MemcpySpec rt Sr
  memset : MemsetSpec rt Sr
  move : MemmoveSpec rt Sr
  compare : BcmpSpec Sr
  rustAlloc : RustAllocSpec rt Sr
  rustAllocZeroed : RustAllocZeroedSpec rt Sr
  rustRealloc : RustReallocSpec rt Sr
  futexWake : FutexWakeSpec Sr
  tls : TlsGetAddrSpec rt Sr tb
  tlsPlt : PltJmp "__tls_get_addr"
  topo : TopologyInitSpec rt Si tb
  pool : PoolInitSpec rt Si tb tlsOff
  once : OnceCallSpec rt Si
  drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) tlsOff
  env : PublicationEnvLookup rt Sr tlsOff

/-- The loaded image and the shared statics at the call of `cpu::prove`. The pool can be set up or not. -/
def PublicationEntry [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (program : Program) (bl : List HeapBlock) (m : MachineData) : Prop :=
  let V := readyVocab tb (tb + addrOf workerIdDtpoffLabel) tlsOff σ m
  let objs := [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)]
  ImageHere proveImage S σ tb tlsOff m ∧ σ.tls 0 = tb ∧
  (∀ r ∈ objs, ∀ q, InRange r.1 r.2 q →
    ¬ InRegions (ProverAsm.Contract.Prove.EntryImage.imageRegions proveImage tb) q) ∧
  GotApart (reg m .rsi) 216 ∧ StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
  (∀ r ∈ [(off (reg m .rsi) 184, 32), (reg m .r8, 48)], NoWrap r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧
  Shim.ProgramNew.TablesOk σ m S objs ∧
  ∃ H, ProverAsm.Contract.Prove.EntryImage.SharedAt V S σ H objs m ∧
    ProverAsm.Contract.Prove.EntryImage.InputsOff shimRepr H (InRange (reg m .rdi) 296) S σ program bl m

/-- The bytes of the transcript's start: the program's IV and the public input. -/
def TranscriptSeedBytesAt (x : Input) (programBase publicBase : BitVec 64) (d : DataMem) : Prop :=
  BytesAt d (off programBase 184) (LeanVM.Protocol.KeccakHash.digestBytes
    (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords x.prog))) ∧
  BytesAt d publicBase (ProverAsm.Contract.Transcript.piBytes (LeanVM.publicInputDigest x.input))

/-- The transcript's start at 118, with the public input's address in the frame. -/
def BuildTranscriptSeedAt (x : Input) (publicBase : BitVec 64) (m : MachineData) : Prop :=
  ProverAsm.Runtime.WordAt m.dmem (ProverAsm.Statement.Commit.X64.frameAt m 472) 8 publicBase.toNat ∧
  TranscriptSeedBytesAt x (ProverAsm.Contract.Layout.proveBuildLoc.program m) publicBase m.dmem

/-- The constructor's `TABLES` is built. -/
def BuildProgramPowersAt [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  GPowTablesAt σ d ∧ ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0

/-- If `TABLES` is built in `d`, it is the same in `d'`, with the same live buffers. -/
def ProgramPowersPreserved [Kraken.Labels] (σ σ' : RtState) (d d' : DataMem) : Prop :=
  BuildProgramPowersAt σ d →
    BuildProgramPowersAt σ' d' ∧ gPowBlocks d' = gPowBlocks d ∧
    (∀ i < 56, d'.get? (off (addrOf gPowTablesLabel) i) = d.get? (off (addrOf gPowTablesLabel) i)) ∧
    (∀ b ∈ gPowBlocks d, ∀ i < b.2, d'.get? (off b.1 i) = d.get? (off b.1 i))

/-- **The publication of the execution, the fixed text.** From the call of `cpu::prove` on a program whose serial run halts: 23 with the run in memory, or a failed allocation or a stop inside a setup; from 23, if each read was written, 69 of `prove_execution` with the same run; and from 69, with the two contracts of `layout_of`, 118 with the build's inputs, 112 with the range error, or a stop. Each is the first arrival at the exits of its stretch (`Before`).
It is a record: its premise `DfKept` is false of a process with glibc, so the text says nothing of one, and nothing may be built on it. -/
def P08ExecutionPublication [Host] : Prop :=
  ∀ (kp kx ko ke S Sr Sd Si Sl : Nat) (rt : Runtime) (σ : RtState) (tb : BitVec 64)
    (tlsOff : Nat) (x : Input) (program : Program)
    (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (m : MachineData),
    Placed Prove.CpuProve.code kp → Placed Execute.ExecuteExecuteWith.code kx →
    Placed Execute.ExecuteExecuteOnce.code ko → Placed Prove.CpuProveExecution.code ke →
    PublicationCalleesPlaced → PublicationEntry S σ tb tlsOff program bl m →
    PublicationCalls rt Sr Sd Si tb tlsOff → PublicationStack rt S Sr Sd Si Sl →
    x.RateOk → ValidInput x → Shim.StartProgram x program →
    Shim.CpuProvePre shimRepr rt S σ x program bl x.rho m → Completed x program y es →
    let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
    let e := publishedRun program y es
    let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
    let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
    let exits := [retOf m, Host.addrOf (kp + 67)]
    Before [retOf m, Host.addrOf (kp + 23)] (fun out ↦
      ProverX64V3Clmul.DispKit.ColdStop out ∨
      (out.pc = Host.addrOf (kp + 23) ∧
      rspOf out.data = rspOf m - 1016#64 ∧ out.data.df = false ∧
      reg out.data .r12 = reg m .rsi ∧
      let ea := off (rspOf out.data) 376
      ∃ σO ebl kbl,
      ProverAsm.Runtime.wordOf out.data.dmem ea 8 ≠ 2 ^ 64 - 1 ∧
      (∀ b ∈ bl, b ∈ σO.live) ∧
      TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) out.data.dmem ∧
      ExecutionPacket rt σO ea (rspOf out.data) e ks ebl kbl out.data.dmem ∧
      ProgramPowersPreserved σ σO m.dmem out.data.dmem ∧
      (∃ T < 2 ^ 64, TopologyAt T out.data.dmem) ∧
      (e.unconstrainedReads = [] →
        Before (Host.addrOf (ke + 69) :: exits) (fun layout ↦
          layout.pc = Host.addrOf (ke + 69) ∧ reg layout.data .rsi = reg m .rsi ∧
          reg layout.data .r8 = reg m .r8 ∧
          TranscriptSeedBytesAt x (reg layout.data .rsi) (reg layout.data .r8) layout.data.dmem ∧
          loc.progLen layout.data = prog.size ∧ loc.memLen layout.data = e.mem.len ∧
          (∀ i : Fin 6, (loc.rows layout.data)[i] = (Shim.ProveExec.rowCounts e.trace).getD i.val 0) ∧
          ∃ σL,
            ExecutionPacket rt σL (ProverAsm.Contract.Layout.execAt layout.data) (reg layout.data .rcx)
              e ks ebl kbl layout.data.dmem ∧
            ProgramPowersPreserved σ σL m.dmem layout.data.dmem ∧
            ProverAsm.Contract.Layout.LayoutOfFragPre rt (Sl + 8) σL loc layout.data ∧
            (ProverAsm.Contract.Bus.Callees.LayoutOfSpec rt Sl →
              ProverAsm.Contract.Layout.LayoutOfFragSpec rt (Sl + 8) Sl
                (Host.addrOf (ke + 69)) (Host.addrOf (ke + 118)) (Host.addrOf (ke + 112)) loc →
              Before (Host.addrOf (ke + 118) :: Host.addrOf (ke + 112) :: exits) (fun next ↦
                (next.pc = Host.addrOf (ke + 118) ∧ rspOf next.data = rspOf layout.data ∧
                  ProverAsm.Contract.Layout.LayoutOfFragOk rt (Sl + 8) σL loc layout.data next.data ∧
                  ProverAsm.Contract.Layout.proveBuildLoc.liveIn next.data ∧
                  ProverAsm.Contract.Layout.proveBuildLoc.program next.data = reg m .rsi ∧
                  BuildTranscriptSeedAt x (reg m .r8) next.data ∧
                  (reg next.data .r13).toNat = x.rho ∧ next.data.df = false ∧
                  (rspOf next.data).toNat % 16 = 0 ∧
                  ∃ σB, ProverAsm.Contract.Layout.FragRt rt (Sl + 8) σL σB (InRegions (loc.frame layout.data))
                      layout.data next.data ∧
                    ProverAsm.Contract.Layout.OwnFrame σB 2888 next.data ∧
                    RtPre rt (Sl + 8) σB next.data ∧
                    ProgramPowersPreserved σ σB m.dmem next.data.dmem ∧
                    BuildExecutionInputs rt (Sl + 8) σB tb tlsOff (reg m .r8) x program bl
                      prog e ks ebl kbl (loc.layoutRs layout.data)
                      layout.data next.data) ∨
                (next.pc = Host.addrOf (ke + 112) ∧
                  ProverAsm.Contract.Layout.LayoutOfFragErr rt (Sl + 8) σL loc layout.data next.data) ∨
                AtStop next) layout)) out))) ⟨m, Host.addrOf kp⟩

end Frozen.P08
