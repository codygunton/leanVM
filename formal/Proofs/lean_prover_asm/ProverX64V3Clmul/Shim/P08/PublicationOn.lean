module

public import ProverX64V3Clmul.Shim.P08.PublicationStatement
public import ProverAsm.Model.End.CallShape

/-!
# P.08: the statement's words at 118, with the program's layout as a parameter

`BuildAdmissionFrameOn`, `BuildExecutionInputsOn` and `BuildWordsOn` are the words of `BuildAdmissionFrame`, `BuildExecutionInputs` and `BuildWords`
(`PublicationStatement.lean`) with one change: the `Program` at the build's start is in the layout of the instance `[CallShape]` (`callRepr`), not in
the C entry's layout (`shimRepr`). That is one line, in `BuildAdmissionFrameOn`; the other two only pass the instance on.

- **The parameter** is the memory layout of the caller's `Program` (and of its witness): how its 216 bytes and its heap blocks hold the instructions,
  hints, function ranges and source lines (`CallShape.progOf`), with the laws the proofs read by. `callerShape` has any function ranges and source
  lines; `shimShape`, the C entry's, has none.
- **The frozen words are the case of the C entry**, word for word: `buildWordsOn_shim` and the two lemmas before it are `rfl`.
- **No new trust.** No trusted file and no contract changes; the instance is a parameter of the words, so a theorem that concludes them for each
  layout proves each case.
- **Not said:** that the released binary's `Program` has any of these layouts, or that the release runs the pinned code.
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (PoolReady ScratchPre Regions RegionsApart)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (CallShape callRepr shimShape)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage (proveImage)
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- **`BuildAdmissionFrame` for the program in the layout `callRepr`.** -/
def BuildAdmissionFrameOn [CallShape] [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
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
  callRepr.programAt d.dmem (loc.program d) program bl ∧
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

/-- **`BuildExecutionInputs` for the program in the layout `callRepr`.** -/
def BuildExecutionInputsOn [CallShape] [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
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
    BuildAdmissionFrameOn rt S σ tb tlsOff pub program bl a d ∧
    ReplayRows x layout a ∧
    a.prog = prog ∧ a.mem = imageOf e.mem ∧ a.trace = e.trace.rows ∧
    a.bytecodeCount = e.trace.bytecodeCount ∧ a.counts = e.trace.counts ∧
    a.cycles = e.cycles ∧ a.memUsed = e.memUsed ∧ a.blocks = ks.lanes.toArray ∧
    a.bytecodeCount.size = a.prog.size ∧
    a.run.span = max (max e.memUsed prog.size) e.trace.counts ∧ a.run.span < 2 ^ 60 ∧
    ProverAsm.Contract.Layout.CountsBelowSpan a ∧ ProverAsm.Contract.Layout.BytecodeCountsBelow a

/-- **`BuildWords` for the program in the layout `callRepr`**: at directive 118 of `prove_execution`, at `next`, after `layout_of`'s part from
`layout`, the build starts on the same run. -/
def BuildWordsOn [CallShape] [Host] (ke Sl : Nat) (rt : Runtime) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit))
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
                    BuildExecutionInputsOn rt (Sl + 8) σB tb tlsOff (reg m .r8) x program bl
                      prog e ks ebl kbl (loc.layoutRs layout.data)
                      layout.data next.data

end

public section

/-- The C entry's case of `BuildAdmissionFrameOn` is the frozen `BuildAdmissionFrame`. -/
theorem buildAdmissionFrameOn_shim : @BuildAdmissionFrameOn shimShape = @BuildAdmissionFrame := rfl

/-- The C entry's case of `BuildExecutionInputsOn` is the frozen `BuildExecutionInputs`. -/
theorem buildExecutionInputsOn_shim : @BuildExecutionInputsOn shimShape = @BuildExecutionInputs := rfl

/-- **The C entry's case of `BuildWordsOn` is the frozen `BuildWords`.** -/
theorem buildWordsOn_shim : @BuildWordsOn shimShape = @BuildWords := rfl

end

end ProverX64V3Clmul.Wave0
