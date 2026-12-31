module

public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Contract.Prove.RunRowsOf
public import ProverAsm.Contract.Prove.TableShared
public import ProverAsm.Contract.Prove.TranscriptInit
public import ProverAsm.Contract.Prove.ColdPool
public import ProverAsm.Contract.Bus.LayoutDrop
public import ProverAsm.Model.End.Replay
public import ProverAsm.Model.Execute.EmitMatch
public import ProverAsm.Model.Segments.SegEmits
public import ProverX64V3Clmul.Shim.ProveExec.RunRepr
public import ProverX64V3Clmul.Shim.CpuProveCuts

/-!
# P.08: the publication of the run, the statement's words

- the vocabulary: `Completed`, `publishedRun`, `ExecutionPacket`, `BuildExecutionInputs` and what they read;
- `PublishedWords`: directive 23 of `cpu::prove`; `LayoutWords`: 69 of `prove_execution`; `BuildWords`: its 118. Each is the text of the statement at that place, for one run `e`, the lanes `ks` and their
  blocks `ebl`, `kbl`. The way from one to the next is not in them.
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (PoolReady ScratchPre Regions RegionsApart)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage (proveImage)
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- The serial walk of the planned input, from the seed to its end `y` with the instructions `es`. -/
def Completed (x : Input) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) : Prop :=
  let d := program.decoded
  let plan := (ProverAsm.Model.Execute.planNew (d.compiled d.hints) d.witness).1
  let input := (x.input.word0, x.input.word1)
  plan.mainFrame < ProverAsm.Model.Execute.maxCells ∧ ProverAsm.Model.Execute.givenTwice d.witness = false ∧
  ∃ m, ProverAsm.Model.Segments.startMem GPow plan input = .ok m ∧
    let initial : WalkState GPow := (m, ProverAsm.Model.Segments.run0 plan, #[])
    ProverAsm.Model.Segments.Walk (ProverAsm.Model.Segments.execInterp plan) .never initial (.ok (false, y)) ∧
    ProverAsm.Model.Segments.WalkRows (ProverAsm.Model.Segments.execInterp plan)
      (ProverAsm.Model.Segments.memEmit plan x.prog) .never initial es

/-- The execution of the serial walk. `counts` is the exclusive bound of the exponents in `execute_once`; it is not the span of the build's power table. -/
def publishedRun (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit) :=
  let n := program.decoded.prog.length
  let e := ProverAsm.Model.Segments.toExecution y
  let bcs := Array.ofFn (n := n) fun i ↦ y.2.1.bytecodeCount i.val
  let rows := (ProverAsm.Model.Trace.record es
    ⟨RowSet.new, Array.replicate n 0, Array.replicate e.mem.len 0⟩).rows.toTables
  ⟨e.mem, e.cycles, e.memUsed, e.unconstrainedReads.toList,
    ⟨rows, bcs, 1 + max (bcs.foldl max 0) y.1.counts⟩⟩

/-- **The rows of the run are those of the replay** of the statement's execution, and `layout_of` reads its sizes. -/
def ReplayRows [Kraken.Labels] (x : Input) (layout : MachineData) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop :=
  ValidInput x → ∀ specRun : LeanVM.Semantics.Execution x.prog, x.execution = .ok specRun →
    ∀ replay : ProverAsm.Model.End.ReplayFacts x.prog x.input specRun,
      ReplayParts x.prog x.input x.adv specRun replay.steps →
      ProverAsm.Contract.Prove.RunRows x.prog specRun.memory replay.steps a ∧
        let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
        loc.progLen layout = 2 ^ x.prog.logSize ∧ loc.memLen layout = 2 ^ specRun.logMemorySize ∧
          loc.rows layout = ProverAsm.Contract.Prove.rowCounts x.prog specRun.memory replay.steps

/-- The run `e` at `ea` and the lanes `ks` at `va`, in live blocks that are apart. -/
def ExecutionPacket [Kraken.Labels] (rt : Runtime) (σ : RtState) (ea va : BitVec 64)
    (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
    (d : DataMem) : Prop :=
  (runRepr Unit).execAt d ea e ebl ∧ (runRepr Unit).vecAt d va ks kbl ∧
    NoWrap ea 296 ∧ NoWrap va 24 ∧
    RtAt rt σ d ∧ BlocksLive σ d (ebl ++ kbl) ∧ Disjoint (ebl ++ kbl)

/-- The bytes of the program's IV and of the public input. -/
def buildSeedRegions (pub : BitVec 64) (d : MachineData) : List Region :=
  [(off (ProverAsm.Contract.Layout.proveBuildLoc.program d) 184, 32), (pub, 48)]

/-- The program's blocks and the constructor's g-power buffers. They stay live in the build. -/
def buildHeldBlocks [Kraken.Labels] (bl : List HeapBlock) (d : DataMem) : List HeapBlock :=
  bl ++ gPowBlocks d

/-- **What the build reads, drops and leaves alone at 118** is live, apart, and off the image, the pool and the stack. -/
def BuildAdmissionFrame [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (tb : BitVec 64) (tlsOff : Nat) (pub : BitVec 64) (program : ProverAsm.Model.Shim.Program)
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

/-- **The build's inputs at 118** are the published run, its rows and the layout that `layout_of` returned. -/
def BuildExecutionInputs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (tb : BitVec 64) (tlsOff : Nat) (pub : BitVec 64) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (prog : Array ProverAsm.Model.Witness.Tables.Op) (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit))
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

/-- **At directive 23** of the call of `cpu::prove` from `m`, at `out`: `execute_with` returned the run `e` and the lanes `ks`. -/
def PublishedWords [Host] (kp : Nat) (rt : Runtime) (σ : RtState) (x : Input) (bl : List HeapBlock) (m : MachineData) (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)) (ks : ProverAsm.Model.Orch.Blocks)
    (ebl kbl : List HeapBlock) (out : MachineState) : Prop :=
      out.pc = Host.addrOf (kp + 23) ∧
      rspOf out.data = rspOf m - 1016#64 ∧ out.data.df = false ∧
      reg out.data .r12 = reg m .rsi ∧
      let ea := off (rspOf out.data) 376
      ∃ σO,
      ProverAsm.Runtime.wordOf out.data.dmem ea 8 ≠ 2 ^ 64 - 1 ∧
      (∀ b ∈ bl, b ∈ σO.live) ∧
      TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) out.data.dmem ∧
      ExecutionPacket rt σO ea (rspOf out.data) e ks ebl kbl out.data.dmem ∧
      ProgramPowersPreserved σ σO m.dmem out.data.dmem ∧
      (∃ T < 2 ^ 64, TopologyAt T out.data.dmem)

/-- **At directive 69** of `prove_execution`, at `layout`, in the call of `cpu::prove` from `m`: `layout_of`'s part starts, on the same run, with the runtime at `σL`. -/
def LayoutWords [Host] (ke Sl : Nat) (rt : Runtime) (σ : RtState) (x : Input) (program : ProverAsm.Model.Shim.Program) (m : MachineData) (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)) (ks : ProverAsm.Model.Orch.Blocks)
    (ebl kbl : List HeapBlock) (σL : RtState) (layout : MachineState) : Prop :=
  let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
  let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc;
          layout.pc = Host.addrOf (ke + 69) ∧ reg layout.data .rsi = reg m .rsi ∧
          reg layout.data .r8 = reg m .r8 ∧
          TranscriptSeedBytesAt x (reg layout.data .rsi) (reg layout.data .r8) layout.data.dmem ∧
          loc.progLen layout.data = prog.size ∧ loc.memLen layout.data = e.mem.len ∧
          (∀ i : Fin 6, (loc.rows layout.data)[i] = (Shim.ProveExec.rowCounts e.trace).getD i.val 0) ∧
            ExecutionPacket rt σL (ProverAsm.Contract.Layout.execAt layout.data) (reg layout.data .rcx)
              e ks ebl kbl layout.data.dmem ∧
            ProgramPowersPreserved σ σL m.dmem layout.data.dmem ∧
            ProverAsm.Contract.Layout.LayoutOfFragPre rt (Sl + 8) σL loc layout.data

/-- **At directive 118** of `prove_execution`, at `next`, after `layout_of`'s part from `layout`: the build starts, on the same run. -/
def BuildWords [Host] (ke Sl : Nat) (rt : Runtime) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit))
    (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock) (σL : RtState) (layout next : MachineState) : Prop :=
  let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
  let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc;
                next.pc = Host.addrOf (ke + 118) ∧ rspOf next.data = rspOf layout.data ∧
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
                      layout.data next.data

end

end ProverX64V3Clmul.Wave0
