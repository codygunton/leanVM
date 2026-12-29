import ProverAsm.Contract.Prove.PublishFacts
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Contract.Prove.PublishStage
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Model.End.ReprLaws
import ProverX64V3Clmul.Execute.ExtraPlaced
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverAsm.Runtime.X64.Budget
import ProverAsm.Runtime.X64.BcmpDf
import ProverX64V3Clmul.Execute.ExecOnce.OnceAll
import ProverX64V3Clmul.Execute.ExecOnce.ImageOnce
import ProverAsm.Contract.Prove.ReplayRowsOf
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
import ProverX64V3Clmul.Runtime.SetupStop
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

/-!
Wave 0, P.08. Interfaces from `b9b-fix` (`eb503720c4897d7c43a75ccde9d79b9d0f2e727f`).
These are proof targets, not trusted assumptions. `4690` is a return to the
segment loop, not the executor's publication. The latter is visible at
`CpuProve:23`, before its copy at `31` and the call to `prove_execution`.
-/

namespace ProverX64V3Clmul.Wave0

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

/-- **P.08a — nonempty finish: fixups, counts and all six appends.**
Sources: `segments.rs` (`finish`), `trace.rs` (`RowSet::append`), pinned
`SegmentsRun:3625–4690`, and `AtFin.finish_to_drops`. The same precedent
contains the exact conditional body theorem on this base. P.07 supplies `AtFin`
from the successful workers; `finG` reads their real arrays, not supplied
surrogates. P.04 supplies placement, stack and memory callees; P.05 supplies
`AtSite` and the joined claim contract (including inline claims). The
`Left` result and the live lanes survive the outputs' drops. `AtStop` is the
existing body's scoped alternative, not a returning receipt or a classification
of the cause of a stop. No-segment and empty-table publication is P.08b. -/
def P08AppendCountFixup [Host] : Prop :=
  ∀ (c : Execute.SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (P : PoolPlace) (l0 : Nat → BitVec 64 × Nat) (z : StackParts)
    (kt kc ka kd ks kk ko kr kg Sf : Nat),
    AtFin c s t yp p n es' bl own σ tb st →
    SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    AtSite c P σ l0 tb (bl ++ own) st.data.dmem → z.Fit (c.S + Execute.WalkMem.walkFrame) P.Sd →
    Placed Execute.SegmentsRun.code c.k → Placed Execute.ExecuteRunClosure02.code kt →
    Placed Execute.FinishClosure2Closure0.code kc → Placed Execute.RowSetAppend.code ka →
    Placed Execute.TraceRowsClosure0.code kd → Placed Execute.TraceRowsClosure03.code ks →
    Placed Execute.TraceRowsClosure02.code kk → Placed DropGlue.RunVec2.oCode ko →
    Placed DropGlue.RowSet.rsCode kr → Placed DropGlue.Seg.sCode kg →
    DfKept → ClaimDrains c.rt P.Sd P.cell P.off → 208 ≤ P.Sd → c.rt.budget ≤ P.Sd →
    ReserveSpecFor coreReserveSym 200 8 true c.rt z.Sr → MemcpySpec z.Sm → RustAllocSpec c.rt z.Sa →
    GrowOneSpecFor eventGrowOneSym 32 8 c.rt z.Sap → MallocSpec c.rt z.Sap →
    ReserveSpecFor coreReserveSym 24 8 true c.rt z.Sap → TlsGetAddrSpec c.rt z.Sap (P.tbs 0) →
    PltJmp "__tls_get_addr" → FreeSpec c.rt z.Sap → FreeSpec c.rt Sf → Sf + 80 ≤ z.Sap →
    ∃ (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)) (F : FinG),
      F = finG c P σ l0 st.data.dmem obl fx z ∧ F.RowSetForm F.d ∧
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem)
          (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
          (σ' : RtState) (pp : BitVec 64) (m : MachineData) (σE : RtState) (l : Nat → BitVec 64 × Nat),
          F.FixOut c.rt σ1 l1 m1 ∧ F.CntOut c.rt σ1 l1 m1 σ2 l2 m2 b ∧ AtR c.k 4690 F.R st' ∧
          F.Left c.rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σE l st'.data.dmem ∧
          (∀ r : RowSet, r.WF → RowSetIn F.d F.rows r.toTables →
            RowSetIn st'.data.dmem F.rows (r.append (F.readParts m2)).toTables) ∧
          ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here c.rt σ2 l2 m2 d1 dS σ' hh pp m ∧
            (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧ BytesAt st'.data.dmem hh.ptr ((F.C σ2 m2).at d1).BE) st

private abbrev Program := ProverAsm.Model.Shim.Program
private abbrev PublishedRun := ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)

/-- P.08b oracle: one successful serial observation of the actual planned input.
The two walk judgments bind the final state and the emitted instructions to the
same seeded interpreter. This fixes the expected result, not the machine route:
inline, segmented and replayed runs must publish the same observation. -/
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

/-- P.08b reference `Execution`, from the same final state as the ordered lane
array. `counts` is the exclusive exponent bound in `execute_once`; it is not
`build`'s (possibly larger) power-table span. -/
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

/-- P.08b's upstream `ReplayParts` seam, stated on the exact base before
`RunRowsOf` is installed there. `prover_end`'s `replayParts_of_execute` supplies
it from `Exec.execute_sound` for the same successful run and `ReplayFacts`;
neither the machine result nor the rows are assumed by this premise. -/
def ReplayParts (prog : LeanIsaProgram) (pi : PublicInput) (adv : Exec.Advice)
    (t : Execution prog) (steps : Array Step) : Prop :=
  ∀ C sm parts, Exec.Ctx.of prog adv = .ok C →
    ((Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind (·.put 1 pi.word1)) = .ok sm →
    ProverAsm.Model.Execute.loopParts C Exec.maxSteps
      ⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ = .ok parts →
    List.Forall₂ (fun p st ↦ ProverAsm.Model.Execute.PartFacts prog C
      (powIndex t.logMemorySize) t.memory p.1 p.2 st) parts steps.toList

end

/-- P.08b's replay side for build-eligible executions. The successful trusted
`Input.execution` pins the image; `ReplayFacts.replay` pins the ordered `Step`
array; `ReplayParts` connects it to the spec executor's actual loop. Neither
the recorded rows nor their agreement are premises. The proof
route is `executeOnce_emits_compiled`, `Trace.record_entries`, and the counter,
memory and ordered-lanes relations. The read-sum condition of `record_entries`
is separate from `ReplayFacts.size`: use the executor's `maxSteps` and the
per-opcode upper bound of 30 accesses. -/
def ReplayRows [Kraken.Labels] (x : Input) (layout : MachineData) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop :=
  ValidInput x → ∀ specRun : LeanVM.Semantics.Execution x.prog, x.execution = .ok specRun →
    ∀ replay : ProverAsm.Model.End.ReplayFacts x.prog x.input specRun,
      ReplayParts x.prog x.input x.adv specRun replay.steps →
      ProverAsm.Contract.Prove.RunRows x.prog specRun.memory replay.steps a ∧
        let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
        loc.progLen layout = 2 ^ x.prog.logSize ∧ loc.memLen layout = 2 ^ specRun.logMemorySize ∧
          loc.rows layout = ProverAsm.Contract.Prove.rowCounts x.prog specRun.memory replay.steps

/-- Same-invocation reachability: one may arrive at a boundary but may not
execute past it to witness a later invocation. -/
private def Before [Host] (exits : List Int64) (post : MachineState → Prop) (src : MachineState) : Prop :=
  Eventually (fun st next ↦ st.pc ∉ exits ∧ ¬ AtStop st ∧
    ¬ ProverAsm.Statement.AtAllocFailure st ∧ step1 Host.exe st next) post src

/-- P.08b heap and byte representation at a named consumer, using the actual
`runRepr` and its allocator owners. Absence of reads, rows or lanes is encoded
as a length, never as exemption from representation or ABI. -/
def ExecutionPacket [Kraken.Labels] (rt : Runtime) (σ : RtState) (ea va : BitVec 64)
    (e : PublishedRun) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
    (d : DataMem) : Prop :=
  (runRepr Unit).execAt d ea e ebl ∧ (runRepr Unit).vecAt d va ks kbl ∧
    NoWrap ea 296 ∧ NoWrap va 24 ∧
    RtAt rt σ d ∧ BlocksLive σ d (ebl ++ kbl) ∧ Disjoint (ebl ++ kbl)

/-- P.08b's two backing ranges for the actual public-input and IV reads. -/
def buildSeedRegions (pub : BitVec 64) (d : MachineData) : List Region :=
  [(off (ProverAsm.Contract.Layout.proveBuildLoc.program d) 184, 32), (pub, 48)]

/-- P.08b/P.09: the actual program's blocks and the constructor's g-power
buffers stay live across build; none are a trace or input block to drop. -/
def buildHeldBlocks [Kraken.Labels] (bl : List HeapBlock) (d : DataMem) : List HeapBlock :=
  bl ++ gPowBlocks d

/-- P.08b/P.09–P.10's physical separation at the admitted `118` cut.
The cold/retained alternatives name the actual scratch and pool footprints.
In both cases they must miss the whole future build stack and the two seed
ranges as well as the live inputs. `ImageHere` supplies diagnostics, TLS
locations and the hole, not callee success or ready TABLES. -/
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
  ProverAsm.Contract.Prove.EntryImage.ImageHere proveImage S σ tb tlsOff d ∧ σ.tls 0 = tb ∧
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
      (2 ≤ T → ProverAsm.Contract.Prove.EntryImage.PoolPlaces σ T pool wp
        (tb + addrOf workerIdDtpoffLabel) sc d.dmem) ∧
      ScratchPre T sc protectedRegions ∧
      ProverAsm.Contract.Layout.BlocksOffPool σ pool wp T sc.tbs d.dmem protectedRegions)

/-- P.08b's projection at the actual build entry. The layout value comes
from the admitted layout return, not a new choice of layout or lane buffer. -/
def BuildExecutionInputs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (tb : BitVec 64) (tlsOff : Nat) (pub : BitVec 64) (x : Input) (program : Program) (bl : List HeapBlock)
    (prog : Array ProverAsm.Model.Witness.Tables.Op) (e : PublishedRun)
    (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
    (L : ProverAsm.Model.Layout.LayoutRs) (layout d : MachineData) : Prop :=
  let loc := ProverAsm.Contract.Layout.proveBuildLoc
  ExecutionPacket rt σ (loc.exec d) (loc.blocks d) e ks ebl kbl d.dmem ∧
  ∃ a : ProverAsm.Contract.Layout.BuildArgs,
    a.At loc d d.dmem ∧ a.layout = L ∧
    (∀ d', (∀ q, a.inputs q → d'.get? q = d.dmem.get? q) → a.At loc d d') ∧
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

/-- P.08b/P.02: machine bodies below the four placed entries, for planning,
the serial and segment walks, their hint and memory callees, fixups/appends
and cleanup. `FileAt` alone does not place any of these bodies. -/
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

/-- P.08b/P.04–P.05: the relative `execute_once` call room is 2896 + 5136 +
5144 (`executeonce-seg/t3`, `Budget.onceRoom`); `cpu::prove` and `execute_with`
add 1024 and 672. A worker also needs its own frame, the segment interpreter
and the bounded-dlog miss below the drain's call. Layout has its separate
prover-frame and callee budget. This is a sufficient stack envelope, not a
measured minimum or a deployment stack-size approval. -/
structure PublicationStack (rt : Runtime) (S Sr Sd Si Sl : Nat) : Prop where
  runtimeBudget : rt.budget ≤ Sr
  serial : Sr + 1024 + 672 + 13176 ≤ S
  setup : Si + 1024 + 672 + 13176 ≤ S
  drain : Sd + drainFrame + 1024 + 672 + 13176 ≤ S
  worker : Sr + 2096 + 2800 + 3168 ≤ Sd
  layout : Sl + 3968 ≤ S

/-- P.08b/P.04: the concrete unset `DBG_PROF` lookup. `EnvCallPre` alone
only pins the register carrying the key address. Restrict the supplier to
a furnished stack, the loaded image and the actual key/lock at the call. -/
def PublicationEnvLookup [Host] (rt : Runtime) (Sr tlsOff : Nat) : Prop :=
  ∀ (c : Execute.ExecOnce.Call) σ' bl, c.rt = rt → Sr + 512 ≤ c.S →
    Spec (Kraken.label! Execute.ExecOnce.envInnerLabel)
      (fun d ↦ Execute.ExecOnce.EnvCallPre c σ' bl d ∧
        ProverAsm.Contract.Prove.EntryImage.FileAt proveImage d.dmem ∧
        ProverAsm.Contract.Prove.EntryImage.LoaderAt proveImage tlsOff d ∧
        BytesAt d.dmem (addrOf Execute.ExecOnce.profKeyLabel) [68, 66, 71, 95, 80, 82, 79, 70] ∧
        ProverAsm.Runtime.WordAt d.dmem (addrOf envLockLabel) 4 0)
      (Execute.ExecOnce.EnvCallPost c σ')

/-- P.08b/P.04–P.05: concrete external contracts used by the publication
proof. `drain` is at the loaded worker-id cell; it does not assert a job
postcondition or assume a ready pool at entry. -/
structure PublicationCalls [Host] (rt : Runtime) (Sr Sd Si : Nat) (tb : BitVec 64) (tlsOff : Nat) : Prop where
  df : DfKept
  malloc : MallocSpec rt Sr
  calloc : CallocSpec rt Sr
  realloc : ReallocSpec rt Sr
  free : FreeSpec rt Sr
  memcpy : MemcpySpec Sr
  memset : MemsetSpec Sr
  move : MemmoveSpec Sr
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

/-- P.08b/P.03–P.05: the actual loaded image and shared executor statics.
`readyVocab` is the pinned instance: it includes an uninitialized or retained
pool, `TOPOLOGY`, `IN_TASK`, `g_pow::TABLES` and the separate bounded-dlog
`TABLE`, with its valid values if built. `SharedAt` keeps the shared state off
the actual ABI objects and stack; `InputsOff` keeps it off the retained program
and witness extents. -/
def PublicationEntry [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (program : Program) (bl : List HeapBlock) (m : MachineData) : Prop :=
  let V := ProverAsm.Contract.Prove.EntryImage.readyVocab tb (tb + addrOf workerIdDtpoffLabel) tlsOff σ m
  let objs := [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)]
  ProverAsm.Contract.Prove.EntryImage.ImageHere proveImage S σ tb tlsOff m ∧ σ.tls 0 = tb ∧
  (∀ r ∈ objs, ∀ q, InRange r.1 r.2 q →
    ¬ InRegions (ProverAsm.Contract.Prove.EntryImage.imageRegions proveImage tb) q) ∧
  GotApart (reg m .rsi) 216 ∧ StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
  (∀ r ∈ [(off (reg m .rsi) 184, 32), (reg m .r8, 48)], NoWrap r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧
  Shim.ProgramNew.TablesOk σ m S objs ∧
  ∃ H, ProverAsm.Contract.Prove.EntryImage.SharedAt V S σ H objs m ∧
    ProverAsm.Contract.Prove.EntryImage.InputsOff shimRepr H (InRange (reg m .rdi) 296) S σ program bl m

/-- P.08b/C5.01 bytes for the pinned transcript initialization. The program's
IV is the hash of the canonical stacked bytecode (`LateImage.iv_bytes` and
`start_okOr`), not a digest supplied by the caller. The two public scalars
have three little-endian limbs each (`LateImage.pi_bytes`). -/
def TranscriptSeedBytesAt (x : Input) (programBase publicBase : BitVec 64) (d : DataMem) : Prop :=
  BytesAt d (off programBase 184) (LeanVM.Protocol.KeccakHash.digestBytes
    (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords x.prog))) ∧
  BytesAt d publicBase (ProverAsm.Contract.Transcript.piBytes (LeanVM.publicInputDigest x.input))

/-- P.08b/C5.01 build-entry seed: `layout_of`'s successful exit saves the
public-input pointer at `472(%rsp)` and leaves the program in R12. -/
def BuildTranscriptSeedAt (x : Input) (publicBase : BitVec 64) (m : MachineData) : Prop :=
  ProverAsm.Runtime.WordAt m.dmem (ProverAsm.Statement.Commit.X64.frameAt m 472) 8 publicBase.toNat ∧
  TranscriptSeedBytesAt x (ProverAsm.Contract.Layout.proveBuildLoc.program m) publicBase m.dmem

/-- P.08b/P.10's constructor-owned tables, excluding the cold `3` arm of
`GPowTablesAt`. The successful arm of `ProgramNewPost` supplies precisely the
live buffers and mapped `COMPLETE` word. This is P.06's `IsaTablesReady`:
`StartPostTables` supplies it from the real successful start and
`IsaTablesKept` carries that constructor state through execution seeding.
It is not a top-level readiness assumption and says nothing about the pool
or bounded-dlog `TABLE`. -/
def BuildProgramPowersAt [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  GPowTablesAt σ d ∧ ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0

/-- P.08b framing for the already constructed tables: if P.06 produced them
at `cpu::prove` entry, the same static, buffers and live owners survive.
`TablesOk` at entry gives placement for both cold and built states. -/
def ProgramPowersPreserved [Kraken.Labels] (σ σ' : RtState) (d d' : DataMem) : Prop :=
  BuildProgramPowersAt σ d →
    BuildProgramPowersAt σ' d' ∧ gPowBlocks d' = gPowBlocks d ∧
    (∀ i < 56, d'.get? (off (addrOf gPowTablesLabel) i) = d.get? (off (addrOf gPowTablesLabel) i)) ∧
    (∀ b ∈ gPowBlocks d, ∀ i < b.2, d'.get? (off b.1 i) = d.get? (off b.1 i))

/-- **P.08b — execution publication and its actual layout/build consumers.**
Sources: `cpu/execute.rs` (`execute_as`, `execute_once`), `cpu/mod.rs`
(`prove`, `prove_execution`), `Contract.Prove.RunRepr` and `Contract.Layout`.
P.04/P.05 supply placement and the actual runtime (including the unset
`DBG_PROF` lookup); `MemcpySpec` is the copy at `CpuProve:30`.
P.06 supplies the completed run and P.08a supplies the nonempty append via
P.07. From the actual ABI entry, the machine reaches its first `CpuProve:23`
with the relational publication post, or the allocation/setup alternative
`ColdStop`. There is no preselected output machine state: the relation
permits different unspecified flags and concrete allocations. From a
return without unwritten reads, the same invocation must reach layout `69`,
with its actual execution inputs and the layout fragment's entry predicate.
For composition, the separate layout implementation must supply its concrete
`LayoutOfSpec` and the `69` to `118`/`112` fragment contract. In that case the
same prefix yields an admitted build entry carrying that layout and the same
execution and lanes, the range refusal, or a named stop, not a later
invocation. This conditional composition does not award layout proof credit
or supply build allocation, TLS or its ready-state proof.
Candidate witness shapes (not receipts): the SET/JUMP plain-loop fixture from
`segments/tests.rs` (zero KECCAK lanes), and `keccak_steps_are_the_serial_ones`
for a nonempty joined path and its shifted-frame serial control. A deployed
witness must reach `23`, `69`, and, when admitted, `118` on the same image;
the pooled case must observe a genuine worker claim and join, cold and
retained as applicable. Changing a published row, a counter, a page value,
the order of different lane states, or the pointer used by the consumer
changes the required representation. -/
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

/-- `Completed` as the draft modules name it. -/
theorem Completed.serial {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (h : Completed x program y es) :
    ∃ m, SerialRun x program m y es := by
  obtain ⟨h1, -, m, h2, h3, h4⟩ := h
  exact ⟨m, h1, h2, h3, h4⟩

/-- **P.08b/P.09: the span of the published run.** `a` holds the three sizes that `build` reads. It needs no replay. -/
theorem published_span {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (hv : ValidInput x)
    (hsp : Shim.StartProgram x program) (h : Completed x program y es) {a : ProverAsm.Contract.Layout.BuildArgs}
    (h1 : a.memUsed = (publishedRun program y es).memUsed) (h2 : a.counts = (publishedRun program y es).trace.counts)
    (h3 : a.prog = (program.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray) : a.run.span < 2 ^ 60 := by
  obtain ⟨m, hr⟩ := h.serial
  have := span_small hv hsp hr h1 h2 (by simp [h3])
  omega

/-- **P.08b: `ReplayRows`** of arguments that hold the published run, at a layout entry whose memory holds the run and the program. -/
theorem replayRows_of_completed [Kraken.Labels] {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit}
    (hsp : Shim.StartProgram x program) (h : Completed x program y es) {a : ProverAsm.Contract.Layout.BuildArgs} {P : Nat} (hp : Publishes program y es P a) {layout : MachineData}
    (he : ProverAsm.Contract.Layout.ExecAt layout.dmem (ProverAsm.Contract.Layout.execAt layout) a)
    (hpr : ProverAsm.Contract.Layout.ProgAt layout.dmem (reg layout .rsi) a.prog) : ReplayRows x layout a := by
  intro hv specRun hex replay hparts
  obtain ⟨m, hr⟩ := h.serial
  have hrows := rows_of_serial hv hsp hr hp hex replay hparts
  exact ⟨hrows, layoutWords_of_args hrows he hpr⟩

open ProverAsm.Model.End (fieldOf)
open ProverAsm.Contract.Prove.EntryImage (ExecEntry PublishStart AtPublished publishVocab oneRun callMine SharedAt InputsOff readyVocab ExecuteOnceSharedIn)

/-- The published run with `P` pages of memory. The code reserves the page of each cell that a dispatch reaches, so `P` can be more than the serial run's. -/
abbrev publishedPages (program : Program) (y : WalkState GPow) (es : List Emit) (P : Nat) : PublishedRun := withPages (publishedRun program y es) P

/-- `ProgramPowersPreserved` from the shared memory's state. -/
theorem powers_preserved [Kraken.Labels] {tb cell : BitVec 64} {off : Nat} {σs σ σ' : RtState} {ms : MachineData} {w d : DataMem} {H : BitVec 64 → Prop}
    (h : ((readyVocab tb cell off σs ms).tabled w).Sh.At σ' d H) : ProgramPowersPreserved σ σ' w d :=
  fun hb ↦ ProverAsm.Contract.Prove.EntryImage.powers_kept h hb.2

/-- `ReplayRows` where the layout entry's memory holds the run at other addresses: `a'` has the layout entry's pointers, `a` the build's. -/
theorem replayRows_of_published [Kraken.Labels] {x : Input} {program : Program} {y : WalkState GPow} {es : List Emit} (hsp : Shim.StartProgram x program)
    (h : Completed x program y es) {a a' : ProverAsm.Contract.Layout.BuildArgs} {P : Nat} (hp : Publishes program y es P a) (hp' : Publishes program y es P a') {layout : MachineData}
    (he : ProverAsm.Contract.Layout.ExecAt layout.dmem (ProverAsm.Contract.Layout.execAt layout) a') (hpr : ProverAsm.Contract.Layout.ProgAt layout.dmem (reg layout .rsi) a'.prog) :
    ReplayRows x layout a := fun hv specRun hex replay hparts ↦ by
  obtain ⟨_, hr⟩ := h.serial
  exact ⟨rows_of_serial hv hsp hr hp hex replay hparts, (replayRows_of_completed hsp h hp' he hpr hv specRun hex replay hparts).2⟩

/-- **P.08b from the start of `cpu::prove`'s call and `execute_once`'s contract in it** (`once`): the run reaches directive 23 with the published run at some `P` pages, or a stop.
From that state, without unwritten reads, it reaches directive 69 of the same call, and from there the admitted build entry, the range refusal or a stop. Each cut is a state that
the run passes, not the first one with its pc (T10). -/
theorem publication_of_once [Host] {kp kx ke S So Sr Sl : Nat} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : Input} {program : Program}
    {bl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {m : MachineData} {H : BitVec 64 → Prop}
    (hkp : Placed Prove.CpuProve.code kp) (hkx : Placed Execute.ExecuteExecuteWith.code kx) (hke : Placed Prove.CpuProveExecution.code ke)
    (hs : PublishStart rt tb tlsOff S x program bl x.rho σ H m) (hdf : DfKept) (hmc : MemcpySpec Sr)
    (hSr : Sr + 1024 ≤ S) (hSo : So + 1024 + 672 ≤ S) (hSl : Sl + 3968 ≤ S) (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hcomp : Completed x program y es)
    {Stp : MachineState → Prop} (once : ExecuteOnceSharedIn Stp (publishVocab tb tlsOff σ m m.dmem) (shimRepr.only (· = program))
      (oneRun (publishedRun program y es) ⟨y.2.2.toList⟩) (pagedRepr Unit) rt So x (fun p ↦ callMine S m p ∨ HeldMem σ H p) σ m) :
    let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
    let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
    let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
    Eventually (step1 Host.exe) (fun out ↦
      Stp out ∨
      (out.pc = Host.addrOf (kp + 23) ∧
      rspOf out.data = rspOf m - 1016#64 ∧ out.data.df = false ∧
      reg out.data .r12 = reg m .rsi ∧
      let ea := off (rspOf out.data) 376
      ∃ P ≥ y.1.pages, let e := publishedPages program y es P
      ∃ σO ebl kbl,
      ProverAsm.Runtime.wordOf out.data.dmem ea 8 ≠ 2 ^ 64 - 1 ∧
      (∀ b ∈ bl, b ∈ σO.live) ∧
      TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) out.data.dmem ∧
      ExecutionPacket rt σO ea (rspOf out.data) e ks ebl kbl out.data.dmem ∧
      ProgramPowersPreserved σ σO m.dmem out.data.dmem ∧
      (∃ T < 2 ^ 64, TopologyAt T out.data.dmem) ∧
      (e.unconstrainedReads = [] →
        Eventually (step1 Host.exe) (fun layout ↦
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
            (ProverAsm.Contract.Prove.EntryImage.LayoutOfFormatSpec rt Sl →
              Eventually (step1 Host.exe) (fun next ↦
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
                AtStop next) layout)) out))) ⟨m, Host.addrOf kp⟩ := by
  intro prog ks loc
  have hpre := hs.pre
  obtain ⟨m1, hser⟩ := hcomp.serial
  obtain ⟨hpub, hmap⟩ : (∀ j < 6, fieldOf m.dmem (reg m .r8) j = (ProverAsm.Statement.publicInputWords x.input).getD j 0) ∧ Mapped m.dmem (reg m .r8) 48 :=
    ⟨hpre.2.2.2.2.2.2.2.2.1, (hpre.2.2.2.2.2.2.2.2.2.2.1 (reg m .r8, 48) (by simp)).1⟩
  obtain ⟨hml, hrl⟩ := run_sizes hv hsp hser (Array.replicate program.decoded.prog.length 0) (Array.replicate (ProverAsm.Model.Segments.toExecution y).mem.len 0)
  have hrows : ∀ n ∈ Shim.ProveExec.rowCounts (publishedRun program y es).trace, n ≤ 2 ^ 30 := hrl _ rfl
  have hlen : program.decoded.prog.length.log2 ≤ 31 := by
    have h1 := hsp.len.2.1
    by_cases h0 : program.decoded.prog.length = 0
    · rw [h0]
      decide
    · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by omega))
  have hsd : ∀ {d : DataMem}, (∀ q, InRange (reg m .rsi) 216 q ∨ InRange (reg m .r8) 48 q → d.get? q = m.dmem.get? q) → TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) d :=
    fun h ↦ ProverAsm.Contract.Prove.EntryImage.seed_bytes hv hsp hpre.2.2.1 hmap hpub h
  have hP : Shim.ProveExec.hF.P = 2936 := rfl
  have hrun := ProverAsm.Contract.Prove.EntryImage.publish_run (Sc := S - 1024) (So := So) hkp hkx hke hs once hlen hml hrows hdf (hmc.up (by omega)) (by omega) (by omega) (by omega)
  rw [show Kraken.label! Shim.cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl] at hrun
  refine hrun.mono fun out h ↦ h.imp_right fun ⟨P, ebl, kbl, σO, HO, hpg, A, h69⟩ ↦ ?_
  have packet : ∀ {σ' : RtState} {d : DataMem} {ea va : BitVec 64}, (runRepr Unit).execAt d ea (publishedPages program y es P) ebl → (runRepr Unit).vecAt d va ks kbl →
      NoWrap ea 296 → NoWrap va 24 → RtAt rt σ' d → (∀ b ∈ ebl ++ kbl, b ∈ σ'.live) → ExecutionPacket rt σ' ea va (publishedPages program y es P) ks ebl kbl d :=
    fun h1 h2 h3 h4 h5 h6 ↦ ⟨h1, h2, h3, h4, h5, ProverAsm.Contract.Prove.EntryImage.blocks_packet h5 h6 A.nodup⟩
  refine ⟨A.pc, A.rsp, A.df, A.r12, P, hpg, σO, ebl, kbl, ?_, A.bl, hsd A.same, packet A.exec A.lanes A.wrap.1 A.wrap.2 A.run A.live, powers_preserved A.state, ?_, fun hu ↦ ?_⟩
  · have := A.tag
    rwa [show fieldOf out.data.dmem (rspOf out.data + BitVec.ofNat 64 376) 0 = ProverAsm.Runtime.wordOf out.data.dmem (off (rspOf out.data) 376) 8 from by
      show ProverAsm.Runtime.wordOf _ (rspOf out.data + BitVec.ofNat 64 376 + BitVec.ofNat 64 (8 * 0)) 8 = _
      rw [Nat.mul_zero, BitVec.add_zero]] at this
  · obtain ⟨T, hT⟩ := A.topo
    exact ⟨T, (ProverAsm.Contract.Prove.EntryImage.ready_facts A.state.1).2.2.2 T hT, hT⟩
  refine (h69 hu).mono fun layout ⟨hpc, mx, σL, HL, ha, hA, E0⟩ ↦ ?_
  obtain ⟨d, pc⟩ := layout
  obtain rfl : pc = _ := hpc
  dsimp only at hA ⊢
  have E := E0.mono (S' := Sl + Shim.ProveExec.hF.P + 8) (by omega)
  obtain ⟨⟨⟨hrt, -, hprog, hex, hvec, hlive, -, -, hr9, -, -, hobj⟩, hO⟩, -⟩ := (⟨E.pre, trivial⟩ : _ ∧ True)
  rw [List.append_assoc] at hlive
  have rsi : reg d .rsi = reg m .rsi := (hA.args .rsi (by simp)).trans ha.rsi
  have r8 : reg d .r8 = reg m .r8 := (hA.args .r8 (by simp)).trans ha.r8
  have rcx : reg d .rcx = reg mx .rcx := hA.args .rcx (by simp)
  have hex69 : ProverAsm.Contract.Layout.execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (ProverAsm.Runtime.wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hframe := E.at69 hA
  -- a byte of the caller's is as at the entries
  have off_ : ∀ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)], ∀ q, InRange o.1 o.2 q →
      (mx.dmem.get? q).isSome ∧ ¬ σL.own q ∧ ¬ scratchRet mx (Sl + Shim.ProveExec.hF.P + 8) q := fun o ho q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact ⟨(hobj o ho).1 i hi, (hobj o ho).2.2 i hi⟩
  have offB : ∀ b ∈ bl ++ (ebl ++ kbl), ∀ q, InRange b.1 b.2 q → (mx.dmem.get? q).isSome ∧ ¬ σL.own q ∧ ¬ scratchRet mx (Sl + Shim.ProveExec.hF.P + 8) q := fun b hb q hq ↦ by
    have hs := E.stack b (hlive b hb) q hq
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact ⟨(hrt.2.2.1.2.2 b (hlive b hb)).1 i hi, hrt.2.2.1.1 b (hlive b hb) i hi, hs⟩
  have seed : ∀ q, InRange (reg m .rsi) 216 q ∨ InRange (reg m .r8) 48 q → (mx.dmem.get? q).isSome ∧ ¬ σL.own q ∧ ¬ scratchRet mx (Sl + Shim.ProveExec.hF.P + 8) q := fun q hq ↦ by
    rw [← ha.rsi, ← ha.r8] at hq
    exact hq.elim (off_ (reg mx .rsi, 216) (by simp) q) (off_ (reg mx .r8, 48) (by simp) q)
  have same69 : ∀ {q}, ¬ scratchRet mx (Sl + Shim.ProveExec.hF.P + 8) q → d.dmem.get? q = mx.dmem.get? q := fun hq ↦ E.same69 hA hq
  have hr69 : (runRepr Unit).execAt d.dmem (reg mx .rdx) (publishedPages program y es P) ebl ∧ (runRepr Unit).vecAt d.dmem (reg mx .rcx) ks kbl :=
    ProverAsm.Contract.Prove.EntryImage.run_move hex hvec
      (fun q hq ↦ same69 (hq.elim (off_ (reg mx .rdx, 296) (by simp) q) (off_ (reg mx .rcx, 24) (by simp) q)).2.2)
      fun b hb q hq ↦ same69 (offB b (List.mem_append_right _ hb) q hq).2.2
  have hp69 : shimRepr.programAt d.dmem (reg mx .rsi) program bl := ProverAsm.Model.End.ProgramRepr.programAt_copy hprog
    (fun i hi ↦ same69 (off_ (reg mx .rsi, 216) (by simp) _ (inRange_offset hi)).2.2)
    fun b hb i hi ↦ same69 (offB b (List.mem_append_left _ hb) _ (inRange_offset hi)).2.2
  have hnw : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦ (hrt.2.2.1.2.2 b (hlive b (List.mem_append_left _ hb))).2.1
  have hpa := progAt_of_programAt hp69 hnw
  have nx := (hobj (reg mx .rdx, 296) (by simp)).2.1
  have nv := (hobj (reg mx .rcx, 24) (by simp)).2.1
  refine ⟨rfl, rsi, r8, ?_, ?_, ?_, fun i ↦ ?_, σL, ?_, powers_preserved (E.state69 hA).1, hframe, fun hlo ↦ ?_⟩
  · rw [rsi, r8]
    exact hsd fun q hq ↦ (same69 (seed q hq).2.2).trans (ha.same q hq)
  · show ProverAsm.Runtime.wordOf d.dmem (off (reg d .rsi) 16) 8 = _
    rw [rsi, ← ha.rsi, (ProverAsm.Bus.X64.wordAt_of_usizeAt hpa.2).2]
    simp [prog]
  · show ProverAsm.Runtime.wordOf d.dmem (off (ProverAsm.Contract.Layout.execAt d) 24) 8 = _
    rw [hex69]
    exact Shim.ProveExec.memLen_word hr69.1
  · show (Vector.ofFn fun t : Fin 6 ↦ ProverAsm.Runtime.wordOf d.dmem (ProverAsm.Contract.Layout.rowCountAt d t.val) 8)[i.val] = _
    rw [Vector.getElem_ofFn]
    show ProverAsm.Runtime.wordOf d.dmem (off (ProverAsm.Contract.Layout.execAt d) (80 + 32 * i.val)) 8 = _
    rw [hex69]
    exact Shim.ProveExec.rows_word hr69.1 i.val i.isLt
  · rw [hex69, rcx]
    exact packet hr69.1 hr69.2 nx nv ⟨hframe.2.2.2.1.2.1, hframe.2.2.2.1.2.2.1, hframe.2.2.2.1.2.2.2.2.1⟩ fun b hb ↦ hlive b (List.mem_append_right _ hb)
  -- the layout's stretch
  refine (E.layout_stage hke (Nat.le_refl _) hlo hA).mono fun next hn ↦ hn.imp (fun ⟨hpc, hok⟩ ↦ ?_) (Or.imp_left fun h ↦ h)
  obtain ⟨n, pc'⟩ := next
  dsimp only at hpc hok ⊢
  obtain ⟨σB, hok'⟩ := ProverAsm.Contract.Prove.EntryImage.layout_ok hok
  obtain ⟨bs, F⟩ := E.facts118 hA hok'
  obtain ⟨-, hfr, -, -, hregs, hslots, -⟩ := id hok'
  obtain ⟨-, p118, x118, v118⟩ := ProverAsm.Contract.Prove.EntryImage.run_at118 F hprog hex hvec
  obtain ⟨g, buf, cap, inputs, B⟩ := ProverAsm.Contract.Prove.EntryImage.argBytes_of_at118 F hu hprog hex hvec
  obtain ⟨-, hoffL⟩ := ProverAsm.Contract.Prove.EntryImage.layout_facts118 F B
  obtain ⟨hrt118, hfrm, hlv⟩ := ProverAsm.Contract.Prove.EntryImage.frame_facts118 F
  have hst := E.state118 hA hok'
  have hI := E.image118 hA hok'
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := E.admit118 hA hok' hst.1.1 F B
  rw [ha.r8] at k6 k9 k10 k11
  have ef : ∀ k, ProverAsm.Statement.Commit.X64.frameAt n k = ProverAsm.Statement.Commit.X64.frameAt d k := fun k ↦ by
    unfold ProverAsm.Statement.Commit.X64.frameAt
    rw [F.rsp]
  have pn : ProverAsm.Contract.Layout.proveBuildLoc.program n = reg m .rsi := F.program.trans ha.rsi
  have hpool := ProverAsm.Contract.Prove.EntryImage.pool_admit hst.1.1 hI F.rt1 k6
  have rf := ProverAsm.Contract.Prove.EntryImage.ready_facts hst.1.1
  refine ⟨hpc, F.rsp, hok, F.liveIn, pn, ⟨?_, ?_⟩, ?_, F.layout.df, by rw [F.rsp]; exact F.align, σB, hfr, ?_, hrt118, powers_preserved hst.1, ?_, ?_⟩
  · have := hslots (ProverAsm.Statement.Commit.X64.frameAt d 472, 8, (reg d .r8).toNat) (by simp [ProverAsm.Contract.Layout.proveLayoutOfLoc])
    rw [ef, ← r8]
    exact this
  · rw [pn]
    exact hsd fun q hq ↦ ((E.carry118 hA hok').1 q (seed q hq).1 (seed q hq).2.1 (seed q hq).2.2).1.trans (ha.same q hq)
  · rw [show reg n .r13 = reg d .r9 from hregs (.r13, fun m ↦ reg m .r9) (by simp [ProverAsm.Contract.Layout.proveLayoutOfLoc]), show reg d .r9 = reg mx .r9 from hA.args .r9 (by simp)]
    exact hr9
  · have fr : ∀ {i}, i < 2888 + 8 → ProverAsm.Runtime.Fragment.InFrag n 2888 (off (rspOf n - BitVec.ofNat 64 8) i) := fun hi ↦ inRange_offset hi
    exact {
      low := by rw [F.rsp]; exact F.own.low
      top := by rw [F.rsp]; exact F.own.top
      map := fun i hi ↦ (hfrm _ (ProverAsm.Contract.Prove.EntryImage.rsp_frag (inRange_offset hi))).1
      own := fun i hi ↦ (hfrm _ (fr hi)).2.1
      got := fun l hl i hi hx ↦ (hfrm _ hx).2.2 l hl i hi (inRange_self (by decide))
      live := hlv }
  · rw [show ProverAsm.Contract.Layout.proveBuildLoc.exec n = reg mx .rdx from F.exec, show ProverAsm.Contract.Layout.proveBuildLoc.blocks n = reg mx .rcx from F.lanes]
    exact packet x118 v118 nx nv F.rt1 fun b hb ↦ (F.old b (List.mem_append_right _ hb)).2.1
  · have hoe := F.objs (reg mx .rdx, 296) (by simp)
    have hop := F.objs (reg mx .rsi, 216) (by simp)
    have hov := F.objs (reg mx .rcx, 24) (by simp)
    have hpb : ∀ g buf cap inputs, Publishes program y es P (argsOf (publishedPages program y es P) g program ks buf cap (loc.layoutRs d) inputs) := fun _ _ _ _ ↦ {
      pages := hpg
      mem := rfl
      memUsed := rfl
      trace := rfl
      bytecodeCount := rfl
      counts := rfl
      prog := rfl
      blocks := by simp [argsOf, ks] }
    have hsp' := published_span hv hsp hcomp (a := argsOf (publishedPages program y es P) g program ks buf cap (loc.layoutRs d) inputs) rfl rfl rfl
    obtain ⟨g', hR', -⟩ := hr69.1
    refine ⟨_, B.at_ n.dmem fun _ _ ↦ rfl, rfl, B.at_, hoffL, fun q hq ↦ ?_, ⟨hI, rf.2.2.1, k8, k7, rf.2.1, rf.1, ?_, ?_, k5, k1, k2, k3, k4, k9, k10, k11, hpool⟩,
      replayRows_of_published hsp hcomp (hpb _ _ _ _) (hpb g' 0 0 fun _ ↦ False) ?_ ?_, by simp [argsOf, prog], rfl, rfl, rfl, rfl, rfl, rfl, by simp [argsOf, ks], by simp [argsOf, publishedRun, withPages],
      by simp [argsOf, prog, ProverAsm.Contract.Layout.BuildArgs.run, ProverAsm.Model.Witness.Columns.Run.span], hsp', fun i _ ↦ ?_, fun i hi ↦ ?_⟩
    · have mine : ∀ {q}, ProverAsm.Contract.Prove.EntryImage.CallerByte ProverAsm.Contract.Prove.EntryImage.noHold (Sl + Shim.ProveExec.hF.P + 8) mx σB n q →
          ¬ σB.own q ∧ ¬ scratchRet n (Sl + 8) q ∧ (InRange (rspOf n) 2888 q → InRange (ProverAsm.Contract.Layout.proveBuildLoc.layout n) 208 q) := fun hc ↦
        ⟨hc.own, fun hx ↦ hc.stack (E.stack118 hA F.rsp (Nat.lt_of_lt_of_le hx (by omega))), fun hx ↦
          absurd (F.stack1 _ (.inr (ProverAsm.Contract.Prove.EntryImage.rsp_frag hx))) hc.stack⟩
      rcases (B.inputs q).1 hq with hx | hx | hx | ⟨b, hb, hx⟩ | hx | ⟨b, hb, hx⟩
      · exact mine (hoe.2 q hx).1
      · exact mine (hov.2 q hx).1
      · exact mine (hop.2 q hx).1
      · exact mine (F.blks b hb q hx).1
      · have hf : InRange (rspOf n) 2888 q := by
          obtain ⟨i, hi, rfl⟩ := range_offset hx
          unfold ProverAsm.Statement.Commit.X64.frameAt
          rw [ProverAsm.Runtime.add_ofNat_add]
          exact inRange_offset (by omega)
        have hfg := ProverAsm.Contract.Prove.EntryImage.rsp_frag hf
        refine ⟨(hfrm q hfg).2.1, fun hs ↦ ?_, fun _ ↦ hx⟩
        have h0 := hrt118.1.1
        have ht := F.own.top
        have h8 := F.own.low
        unfold NoWrap at ht
        have e1 : (rspOf n).toNat = (rspOf d).toNat := congrArg _ F.rsp
        have e2 := ProverAsm.Runtime.Fragment.sub_toNat (x := rspOf n) (n := Sl + 8) h0
        obtain ⟨i, hi, rfl⟩ := range_offset hx
        have e3 : (ProverAsm.Statement.Commit.X64.frameAt n 2432 + BitVec.ofNat 64 i).toNat = (rspOf n).toNat + (2432 + i) := by
          unfold ProverAsm.Statement.Commit.X64.frameAt
          rw [ProverAsm.Runtime.add_ofNat_add]
          exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
        unfold scratchRet at hs
        rw [NativeRustcX64.Sym.inRange_iff (by omega), e3] at hs
        omega
      · exact mine ((F.news b hb).2.2.2 q hx)
    · obtain ⟨T, hT⟩ := hst.2
      exact ⟨T, rf.2.2.2 T hT, hT⟩
    · rw [pn, ← ha.rsi]
      exact p118
    · rw [hex69]
      exact hR'.execAt nx hu
    · rw [rsi, ← ha.rsi]
      exact hpa.1
    · have h1 := image_count_le hser P i
      show ((imageOf (pagedMem y P)).cell i).count < max (max _ _) (1 + max _ y.1.counts)
      omega
    · show (bcCounts program y)[i] < 1 + max ((bcCounts program y).foldl max 0) y.1.counts
      have := le_foldl_max (bcCounts program y) hi
      omega


/-- **P.08b, composed**: `publication_of_once` with `execute_once`'s contract from `once_in`. The premises, each with its supplier:

- `hkp` to `hkm`, `hcode`: the placed code (P.02);
- `hs`: the start of the call (`publish_start` from Prove's entry, `publishStart_of_entry` from the frozen `PublicationEntry`);
- `loaded`: the executor's image in memory at the start (P.02, P.03; its `link.path` is the `hpath` of `publish_start`);
- `lone`, `hbc`, `hdf`, `topo`, `pool`, `drain`: the C library, the two setups and the pool's dispatcher (P.04); `henv`: the lookup of `DBG_PROF` (`envSite_of_frozen`);
- `hseg`: `segments::run` (P.05 to P.07); `hwalk`: `walk::<Mem>`;
- `hcomp`: the serial observation of the run.

The stops are any `Stp` that has an allocation failure and a stop inside a setup (`hStp`), and that a dispatch allows (`hst`). -/
theorem publication_reaches [Host] {kp kx ko ke kr km S So S' Sl St Sp Sd : Nat} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : Input} {program : Program}
    {bl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {m : MachineData} {H : BitVec 64 → Prop} {Stp : MachineState → Prop}
    (hkp : Placed Prove.CpuProve.code kp) (hkx : Placed Execute.ExecuteExecuteWith.code kx) (hko : Placed Execute.ExecuteExecuteOnce.code ko)
    (hke : Placed Prove.CpuProveExecution.code ke) (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed Execute.ExecuteMemMem.code km) (hcode : Execute.ExecOnce.OnceCode)
    (hs : PublishStart rt tb tlsOff S x program bl x.rho σ H m)
    (loaded : Execute.ExecOnce.ExecLoaded (fun q ↦ callMine S m q ∨ HeldMem σ H q) σ m tb tlsOff)
    (lone : LoneLib rt tb) (hbc : BcmpSpec rt.budget) (hdf : DfKept) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb tlsOff)
    (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) tlsOff)
    (hSo : So = S' + Execute.ExecOnce.segRunFrame + Execute.ExecOnce.frameSize) (hS : So + 1024 + 672 ≤ S) (hSl : Sl + 3968 ≤ S) (hroom : rt.budget + Execute.ExecOnce.onceCallRoom ≤ S' + Execute.ExecOnce.segRunFrame)
    (roomT : St + 8 ≤ S' + Execute.ExecOnce.segRunFrame) (roomP : Sp + 8 ≤ S' + Execute.ExecOnce.segRunFrame) (roomD : Sd + drainFrame ≤ S' + Execute.ExecOnce.segRunFrame) (roomC : rt.budget + 656 ≤ Sd)
    (henv : Execute.ExecOnce.EnvLookupSite rt (S' + Execute.ExecOnce.segRunFrame) tlsOff)
    (hStp : ∀ st, DispKit.ColdStop st → Stp st) (hst : StopsOk Stp)
    (hseg : Execute.ExecOnce.SegRunAtOnce Stp rt tb tlsOff S S' x program σ H m)
    (hwalk : ∀ R, Execute.ExecOnce.WalkMemIn Stp (Execute.WalkMem.fixedKit R Execute.WalkMem.rowsHeld) rt (S' + 2448)
      (Execute.ExecOnce.seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hcomp : Completed x program y es) :
    let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
    let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
    let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
    Eventually (step1 Host.exe) (fun out ↦
      Stp out ∨
      (out.pc = Host.addrOf (kp + 23) ∧
      rspOf out.data = rspOf m - 1016#64 ∧ out.data.df = false ∧
      reg out.data .r12 = reg m .rsi ∧
      let ea := off (rspOf out.data) 376
      ∃ P ≥ y.1.pages, let e := publishedPages program y es P
      ∃ σO ebl kbl,
      ProverAsm.Runtime.wordOf out.data.dmem ea 8 ≠ 2 ^ 64 - 1 ∧
      (∀ b ∈ bl, b ∈ σO.live) ∧
      TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) out.data.dmem ∧
      ExecutionPacket rt σO ea (rspOf out.data) e ks ebl kbl out.data.dmem ∧
      ProgramPowersPreserved σ σO m.dmem out.data.dmem ∧
      (∃ T < 2 ^ 64, TopologyAt T out.data.dmem) ∧
      (e.unconstrainedReads = [] →
        Eventually (step1 Host.exe) (fun layout ↦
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
            (ProverAsm.Contract.Prove.EntryImage.LayoutOfFormatSpec rt Sl →
              Eventually (step1 Host.exe) (fun next ↦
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
                AtStop next) layout)) out))) ⟨m, Host.addrOf kp⟩ := by
  obtain ⟨m1, hser⟩ := hcomp.serial
  subst hSo
  exact publication_of_once hkp hkx hke hs hdf lone.mem.copy (by omega) hS hSl hv hsp hcomp
    (Execute.ExecOnce.once_in (Block := Unit) hko hs loaded.image hsp hv hser (DispKit.setupStops_cold hStp) (fun _ h ↦ h) (fun st h ↦ hStp st (.inl h)) hst roomT roomP topo pool roomD roomC drain lone hbc hcode hroom henv loaded.key hdf hkr hkm hseg hwalk)

/-- **`CpuProvePreGot` from the frozen premises**: `PublicationEntry` says that the program is off the GOT slots. -/
theorem preGot_of_entry [Kraken.Labels] {rt : Runtime} {S ρ : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : Input} {program : Program} {bl : List HeapBlock}
    {m : MachineData} (h : Shim.CpuProvePre shimRepr rt S σ x program bl ρ m) (hE : PublicationEntry S σ tb tlsOff program bl m) :
    Shim.CpuProvePreGot shimRepr rt S σ x program bl ρ m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨h12, hE.2.2.2.1⟩, h13⟩

/-- **The start of the call from the frozen `PublicationEntry`**, with its shared memory `H` named. The frozen text does not give: `fixed` (T12), `program_off` (T13), `result` (T14),
`inputGot`, `inputOff` (T16: the public input is off the GOT slots, the program and the result). `publish_start` has them all from Prove's entry. -/
theorem publishStart_of_entry [Kraken.Labels] {S : Nat} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : Input} {program : Program} {bl : List HeapBlock}
    {m : MachineData} (hent : PublicationEntry S σ tb tlsOff program bl m) (hrate : x.RateOk) (hpre : Shim.CpuProvePre shimRepr rt S σ x program bl x.rho m)
    {H : BitVec 64 → Prop} (hsh : SharedAt (readyVocab tb (tb + addrOf workerIdDtpoffLabel) tlsOff σ m) S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)] m)
    (hin : InputsOff shimRepr H (InRange (reg m .rdi) 296) S σ program bl m)
    (fixed : ∀ q, HeldMem σ H q → ¬ ProverAsm.Statement.Commit.X64.InRegions proveImage.fixed q) (program_off : ∀ q, InRange (reg m .rsi) 216 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (result : ∀ q, InRange (reg m .rsi) 216 q → ¬ InRange (reg m .rdi) 296 q) (inputGot : GotApart (reg m .r8) 48)
    (inputOff : ∀ q, InRange (reg m .r8) 48 q → ¬ InRange (reg m .rsi) 216 q ∧ ¬ InRange (reg m .rdi) 296 q) : PublishStart rt tb tlsOff S x program bl x.rho σ H m := by
  have hpreG := preGot_of_entry hpre hent
  obtain ⟨himg, -, hobjs, hgot, hstk, hseed, -, -⟩ := hent
  obtain ⟨g1, wbl, g2, g3⟩ := hin
  exact {
    pre := hpreG
    rate := hrate
    shared := hsh
    inputs := ⟨g1, wbl, g2, fun b hb ↦ ⟨(g3 b hb).1, (g3 b hb).2.1, fun i hi ↦ ⟨((g3 b hb).2.2 i hi).1, id⟩⟩⟩
    image := himg
    objs := hobjs
    stack := hstk
    got := hgot
    fixed := fixed
    prog := program_off
    result := result
    input := fun q hq b hb hx ↦ (hseed (reg m .r8, 48) (by simp)).2 q hq b hb hx
    inputGot := inputGot
    inputOff := inputOff }

/-- **The lookup at its site from the frozen `PublicationEnvLookup`**: at the call of `execute_once` that would start in the lookup's own memory, with the runtime behind the shared
memory. -/
theorem envSite_of_frozen [Host] {rt : Runtime} {Sr S tlsOff : Nat} (h : PublicationEnvLookup rt Sr tlsOff) (hS : Sr + 512 ≤ S) : Execute.ExecOnce.EnvLookupSite rt S tlsOff := by
  intro Sh hSh σ d m0 hc hrsi hsp hrdi hf hl
  obtain ⟨r, H', rfl, hr, hs, -, hst⟩ := rtPre_unview hc.rtp
  let c : Execute.ExecOnce.Call := ⟨rt, S, r, [], 0, { m0 with dmem := d.dmem }⟩
  have hbase : c.fr.base = rspOf d := hsp.symm
  have hcall : Execute.ExecOnce.EnvCallPre c r [] d := {
    rt := {
      at' := ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.1⟩
      own := fun _ ho ↦ .inl ho
      live := fun _ ↦ ⟨.inr, fun h ↦ h.resolve_left List.not_mem_nil⟩
      handed := fun _ hb ↦ absurd hb List.not_mem_nil
      hole := fun _ _ h ↦ h
      threads := ⟨rfl, rfl⟩ }
    rsp := hsp
    kept := fun _ _ h ↦ h
    df := hc.df
    rdi := by rw [hbase]; exact hrdi
    rsi := hrsi
    rdx := hc.len
    areas := fun _ _ _ _ _ ↦ rfl }
  have hkey : BytesAt d.dmem (addrOf Execute.ExecOnce.profKeyLabel) [68, 66, 71, 95, 80, 82, 79, 70] := by
    have := hc.key
    rwa [hrsi] at this
  refine (h c r [] rfl hS d ⟨hcall, hf, hl, hkey, (hSh hs).1⟩).mono fun st ⟨a, b, hdf, ⟨r', hpost, hng, hlive, hhole⟩, w1, w8⟩ ↦ ?_
  rw [hbase, ← hrdi] at hpost w1
  have e : c.fr.base + 224#64 = reg d .rdi + 8#64 := by rw [hbase, hrdi, BitVec.add_assoc]; rfl
  rw [e] at w8
  obtain ⟨p1, p2, p3⟩ := post_plain hs hst (fun q hq hx ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hq
    exact (hc.resOff i hi).1 (.inr (.inl hx))) hpost hng hlive
  exact ⟨a, b, hdf, ⟨_, p1, p2, p3, hhole⟩, w1, w8⟩

/-- **The bodies that P.08 needs are placed**: `PublicationCalleesPlaced` has them, but for those of `extraCode` (`ExtraPlaced`). -/
theorem walkPlaced_of_frozen [Host] (hC : PublicationCalleesPlaced) (hX : Execute.ExtraPlaced) : Execute.WalkMem.WalkMemPlaced := by
  have h : ∀ c ∈ Execute.WalkMem.walkMemCode, ∃ k, Placed c k := by
    unfold PublicationCalleesPlaced ProverAsm.Commit.X64.Absorb.CodePlaced at hC
    unfold Execute.ExtraPlaced Execute.extraCode at hX
    simp only [Execute.WalkMem.walkMemCode, Execute.WalkMem.walkHintsCode, Execute.WalkMem.walkFmtCode, List.cons_append, List.nil_append, List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first
      | (refine hC _ ?_; simp only [List.mem_cons, true_or, or_true]; done)
      | (refine hX _ ?_; simp only [List.mem_cons, true_or, or_true])
      | exact fun _ h ↦ absurd h List.not_mem_nil
  exact .of_codes (fns := Execute.WalkMem.walkMemCode.map fun c ↦ ("", c)) (by rw [List.map_map]; exact fun c hc ↦ List.mem_map.2 ⟨c, hc, rfl⟩) fun f hf ↦ by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact h c hc

/-- `isa::keccak::place_value`, which `WalkMemPlaced` does not have. -/
theorem placeValue_of_frozen [Host] (hC : PublicationCalleesPlaced) : ∃ k, Placed Execute.KeccakPlaceValue.code k :=
  hC _ (by simp only [List.mem_cons, true_or, or_true])

/-- The label of a placed function is its first directive's address. -/
theorem label_first [Host] {k o : Nat} {l : Kraken.Label} (hl : Kraken.label! l = Host.addrOf (k + o)) (ho : o = 0) :
    Kraken.label! l = Host.addrOf k := by
  subst ho
  exact hl

/-- `Plan::new`'s closure and what it calls. -/
theorem planCode_of_frozen [Host] (hC : PublicationCalleesPlaced) (W : Execute.WalkMem.WalkMemPlaced) :
    ∃ kc kn kg kf kr ka, Execute.ExecOnce.PlanJob.PlanCode kc kn kg kf kr ka := by
  obtain ⟨kr, hr⟩ : ∃ k, Placed Execute.ExecuteFoldClosure0.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨kc, hc⟩ : ∃ k, Placed Execute.ExecutePlanClosure0.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨kn, hn⟩ : ∃ k, Placed Execute.ExecutePlanNext.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨kg, hg⟩ := W.drowVecGrowOne
  obtain ⟨kf, hf⟩ := W.finishGrow
  obtain ⟨ka, ha⟩ := W.fallibleCapacity
  exact ⟨kc, kn, kg, kf, kr, ka, {
    clos := hc
    closAt := label_first (hc.label Execute.ExecutePlanClosure0.entry_at) rfl
    next := hn
    nextAt := label_first (hn.label Execute.ExecutePlanNext.entry_at) rfl
    grow := hg
    finish := hf
    rehash := hr
    alloc := ha }⟩

/-- **The code that `execute_once` calls**, from the same two premises. -/
theorem onceCode_of_frozen [Host] (hC : PublicationCalleesPlaced) (hX : Execute.ExtraPlaced) : Execute.ExecOnce.OnceCode := by
  have W := walkPlaced_of_frozen hC hX
  have h1 : ∃ k, Placed Execute.ExecuteFoldClosure0.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  have h2 : ∃ k, Placed Runtime.GrowOneVerifier.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  have h3 : ∃ k, Placed Bus.LeafBlockGrowOne.code k := hX _ (by simp only [Execute.extraCode, List.mem_cons, true_or, or_true])
  have h4 : ∃ k, Placed Isa.RawVecInnerFinishGrow2.code k := hX _ (by simp only [Execute.extraCode, List.mem_cons, true_or, or_true])
  exact ⟨W.format, W.execErrorNew, h1, W.fallibleCapacity, h3, W.finishGrow, h2, h4, W.hints.toDlogPlaced.toClosurePlaced, W.memGrow, W.cellGrowOne,
    planCode_of_frozen hC W⟩

/-- The lookup's contract does not read the budget. -/
theorem envSite_budget [Host] {rt : Runtime} {S tlsOff b : Nat} (h : Execute.ExecOnce.EnvLookupSite rt S tlsOff) :
    Execute.ExecOnce.EnvLookupSite (rt.withBudget b) S tlsOff := fun Sh hSh σ d m0 hc h1 h2 h3 h4 h5 ↦ h Sh hSh σ d m0 { hc with } h1 h2 h3 h4 h5

/-- The contract of `execute_once` does not read the budget. -/
theorem once_budget [Host] {Trace Block : Type} {Stp : MachineState → Prop} {V : ProverAsm.Contract.Prove.EntryImage.ExecVocab} {PR : ProverAsm.Model.End.ProgramRepr} {R : ProverAsm.Contract.Prove.EntryImage.OnceRel Trace Block}
    {XR : ProverAsm.Contract.Prove.ExecRepr Trace Block} {rt : Runtime} {S b : Nat} {x : Input} {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData}
    (h : ExecuteOnceSharedIn Stp V PR R XR (rt.withBudget b) S x Z σ0 m0) : ExecuteOnceSharedIn Stp V PR R XR rt S x Z σ0 m0 :=
  fun σ H program bl seg m hm ↦ (h σ H program bl seg m { hm with }).mono fun _ h ↦ h.imp_left fun ⟨a, b, σ', H', hS, hr⟩ ↦ ⟨a, b, σ', H', { hS with }, hr⟩

/-- **The bodies that `segments::run` reaches**, from the same two premises. -/
theorem segPlaced_of_frozen [Host] (hC : PublicationCalleesPlaced) (hX : Execute.ExtraPlaced) : Execute.SegRun.Top.SegRunPlaced := by
  unfold PublicationCalleesPlaced ProverAsm.Commit.X64.Absorb.CodePlaced at hC
  unfold Execute.ExtraPlaced Execute.extraCode at hX
  unfold Execute.SegRun.Top.SegRunPlaced
  simp only [Execute.SegRun.Top.segRunCode, Execute.SegRun.Top.Merge.mergeFnCodes, Execute.WalkMem.walkMemCode, Execute.WalkMem.walkHintsCode, Execute.WalkMem.walkFmtCode,
    List.cons_append, List.nil_append, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first
    | (refine hC _ ?_; simp only [DropGlue.RunVec2.oCode, DropGlue.RowSet.rsCode, DropGlue.Seg.sCode, List.mem_cons, true_or, or_true]; done)
    | (refine hX _ ?_; simp only [List.mem_cons, true_or, or_true])
    | exact fun _ h ↦ absurd h List.not_mem_nil

/-- **P.08b with `execute_once` proved**: `segments::run` and `walk::<Mem>` are in `once_closed`. Beside the frozen premises:

- `hRC`: the runtime's contracts at `Sr`, with `drain` up to `Sw`: `segments::run` needs contracts that `PublicationCalls` lacks;
- `hSd`: the room of a claim, 160 bytes more than `PublicationStack.worker` gives; `hSw`: `drain`'s contract has it;
- `hX`: the bodies that `PublicationCalleesPlaced` lacks; `hs`, `loaded`: the start of the call and the executor's image.

The stops are those of this call's own run (`Runs` from its entry): an allocation failure or a claim that unwinds (`JoinStop`), or a stop inside a setup of the pool that
this run calls, before the setup returns (`SetupStopIn`). -/
theorem publication_closed [Host] {kp kx ko ke S Sr Sd Si Sl Sw : Nat} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : Input} {program : Program}
    {bl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {m : MachineData} {H : BitVec 64 → Prop}
    (hkp : Placed Prove.CpuProve.code kp) (hkx : Placed Execute.ExecuteExecuteWith.code kx) (hko : Placed Execute.ExecuteExecuteOnce.code ko)
    (hke : Placed Prove.CpuProveExecution.code ke) (hK : PublicationCalleesPlaced) (hX : Execute.ExtraPlaced)
    (hRC : RuntimeContracts rt Sr Sw tb (tb + addrOf workerIdDtpoffLabel) tlsOff) (hdf : DfKept) (hE : PublicationEnvLookup rt Sr tlsOff) (hSt : PublicationStack rt S Sr Sd Si Sl)
    (hSd : Sr + 8224 ≤ Sd) (hSw : Sd ≤ Sw)
    (hs : PublishStart rt tb tlsOff S x program bl x.rho σ H m)
    (loaded : Execute.ExecOnce.ExecLoaded (fun q ↦ callMine S m q ∨ HeldMem σ H q) σ m tb tlsOff)
    (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hcomp : Completed x program y es) :
    let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
    let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
    let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
    Eventually (step1 Host.exe) (fun out ↦
      (Execute.SegRun.Top.Prep.JoinStop out ∧ DispKit.Runs Host.exe ⟨m, Host.addrOf kp⟩ out ∨
        DispKit.SetupStopIn (rt.withBudget Sr) tb tlsOff ⟨m, Host.addrOf kp⟩ out) ∨
      (out.pc = Host.addrOf (kp + 23) ∧
      rspOf out.data = rspOf m - 1016#64 ∧ out.data.df = false ∧
      reg out.data .r12 = reg m .rsi ∧
      let ea := off (rspOf out.data) 376
      ∃ P ≥ y.1.pages, let e := publishedPages program y es P
      ∃ σO ebl kbl,
      ProverAsm.Runtime.wordOf out.data.dmem ea 8 ≠ 2 ^ 64 - 1 ∧
      (∀ b ∈ bl, b ∈ σO.live) ∧
      TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) out.data.dmem ∧
      ExecutionPacket rt σO ea (rspOf out.data) e ks ebl kbl out.data.dmem ∧
      ProgramPowersPreserved σ σO m.dmem out.data.dmem ∧
      (∃ T < 2 ^ 64, TopologyAt T out.data.dmem) ∧
      (e.unconstrainedReads = [] →
        Eventually (step1 Host.exe) (fun layout ↦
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
            (ProverAsm.Contract.Prove.EntryImage.LayoutOfFormatSpec rt Sl →
              Eventually (step1 Host.exe) (fun next ↦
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
                AtStop next) layout)) out))) ⟨m, Host.addrOf kp⟩ := by
  have f1 : Execute.ExecOnce.segRunFrame = 5136 := rfl
  have f2 : Execute.ExecOnce.frameSize = 2896 := rfl
  have f3 : drainFrame = 128 := rfl
  have f4 : Execute.SegRun.workerFrame = 2096 := rfl
  have f5 : Execute.WalkMem.walkFrame = 2688 := rfl
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hSt
  obtain ⟨S', hS'⟩ : ∃ S', S' + Execute.ExecOnce.segRunFrame + Execute.ExecOnce.frameSize + 1024 + 672 = S := ⟨S - 9728, by omega⟩
  obtain ⟨Sc, hSc⟩ : ∃ Sc, Sc + Execute.SegRun.workerFrame = Sd := ⟨Sd - 2096, by omega⟩
  obtain ⟨km, hkm⟩ : ∃ k, Placed Execute.ExecuteMemMem.code k := hK _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨ks, hks⟩ : ∃ k, Placed Execute.SegmentsRun.code k := hK _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨m1, hser⟩ := hcomp.serial
  have hs' : PublishStart (rt.withBudget Sr) tb tlsOff S x program bl x.rho σ H m := { hs with }
  have henv : Execute.ExecOnce.EnvLookupSite rt (S' + Execute.ExecOnce.segRunFrame) tlsOff := envSite_of_frozen hE (by omega)
  have once := (Execute.ExecOnce.once_closed_in (S := S') (Sc := Sc) (Block := Unit) hko hks hkm (onceCode_of_frozen hK hX) (segPlaced_of_frozen hK hX) hX hs' loaded hsp hv
    hser hRC hdf (envSite_budget henv) (by omega) (by omega) (by omega)).tied ⟨m, Host.addrOf kp⟩
      (G := fun out ↦ Execute.SegRun.Top.Prep.JoinStop out ∧ DispKit.Runs Host.exe ⟨m, Host.addrOf kp⟩ out ∨
        DispKit.SetupStopIn (rt.withBudget Sr) tb tlsOff ⟨m, Host.addrOf kp⟩ out)
      (fun _ h1 h2 ↦ .inl ⟨h1, h2⟩) fun _ h ↦ h.imp_left fun h ↦ ⟨.inl h.1, h.2⟩
  exact (DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim)
    (publication_of_once hkp hkx hke hs hdf hRC.1.2.2.1 (by omega) (by omega) b6 hv hsp hcomp (once_budget once))).mono
      fun _ h ↦ h.1.imp_left fun hs ↦ hs.resolve_right fun hn ↦ hn h.2

end ProverX64V3Clmul.Wave0

#print axioms ProverX64V3Clmul.Wave0.published_span
#print axioms ProverX64V3Clmul.Wave0.replayRows_of_completed

#print axioms ProverX64V3Clmul.Wave0.publication_reaches

#print axioms ProverX64V3Clmul.Wave0.publishStart_of_entry

#print axioms ProverX64V3Clmul.Wave0.envSite_of_frozen

#print axioms ProverX64V3Clmul.Wave0.onceCode_of_frozen

#print axioms ProverX64V3Clmul.Wave0.preGot_of_entry

#print axioms ProverX64V3Clmul.Wave0.segPlaced_of_frozen

#print axioms ProverX64V3Clmul.Wave0.publication_closed
