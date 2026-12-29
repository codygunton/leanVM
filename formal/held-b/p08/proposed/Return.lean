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
import ProverX64V3Clmul.Execute.ExtraPlaced
import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Contract.Prove.PublishFacts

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
  worker : Sr + 2096 + 2800 + 3168 + 160 ≤ Sd
  once : Sr + 2960 ≤ Si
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
def PublicationEntry [Host] (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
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
  (∀ q, InRange (reg m .rsi) 216 q → (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ InRange (reg m .rdi) 296 q) ∧
  GotApart (reg m .r8) 48 ∧
  (∀ q, InRange (reg m .r8) 48 q → ¬ InRange (reg m .rsi) 216 q ∧ ¬ InRange (reg m .rdi) 296 q) ∧
  ∃ H, ProverAsm.Contract.Prove.EntryImage.SharedAt V S σ H objs m ∧
    ProverAsm.Contract.Prove.EntryImage.InputsOff shimRepr H (InRange (reg m .rdi) 296) S σ program bl m ∧
    (∀ q, HeldMem σ H q → ¬ InRegions proveImage.fixed q) ∧
    Execute.ExecOnce.ExecLoaded (fun q ↦ ProverAsm.Contract.Prove.EntryImage.callMine S m q ∨ HeldMem σ H q) σ m tb tlsOff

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

/-- The published run with `P` pages of memory: the code reserves the page of each cell that a dispatch reaches. -/
abbrev publishedPages (program : Program) (y : WalkState GPow) (es : List Emit) (P : Nat) : PublishedRun := withPages (publishedRun program y es) P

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
    PublicationCalleesPlaced → Execute.ExtraPlaced → PublicationEntry S σ tb tlsOff program bl m →
    PublicationCalls rt Sr Sd Si tb tlsOff → PublicationStack rt S Sr Sd Si Sl →
    x.RateOk → ValidInput x → Shim.StartProgram x program →
    Shim.CpuProvePre shimRepr rt S σ x program bl x.rho m → Completed x program y es →
    let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
    let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
    let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
    let exits := [retOf m, Host.addrOf (kp + 67)]
    Before [retOf m, Host.addrOf (kp + 23)] (fun out ↦
      ProverX64V3Clmul.DispKit.ColdStop out ∨ out.pc = Kraken.label! resumeUnwindLabel ∨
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

end ProverX64V3Clmul.Wave0
