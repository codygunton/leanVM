module

public import ProverX64V3Clmul.Shim.PoolEntry.BuildStatement

/-!
# P.05 in its frozen words (x86-64)

`P05` is the frozen statement of the pool in the first part of the prover, word for word. The text was written on the commit `eb503720c4`. Four definitions that it reaches have other words today:

- `TraceAt`: the buffer of `bytecode_count` is at a multiple of 8. Today it is a multiple of 4 (`Vec32At`);
- `CountersInv`: the same buffer;
- `LinkOk`: all objects of a group are pairwise apart. Today two tables of equal bytes can be at one address (`GroupApart`);
- `PoolPlaces`: three clauses. Today there is a fourth, `words`.

Here are the frozen forms of these four and of each definition between them and `P05`. Every other name is the one of the package. Its words are the same at both commits: this is a comparison of the source
texts of the 11,112 constants that `P05` reaches, and not of elaborated terms.

**Three changes of notation.** `BuildArgs.At a loc m d` stands for `a.At loc m d`, as the dot names the definition of today. `FillClaimIn` stands for `ProverAsm.Layout.TableFill.FillClaimIn`, for the same
reason. `P05ColdProgress` writes out the types of `cold_setup` and `seg_cold`, which the
frozen text takes with `type_of%`; `coldProgress` proves it from these two. `P05ClaimLib` has the frozen premise `DfKept`, where the one of the package has `LibDf`.
-/

namespace Frozen.P05

@[expose] public section

/-! ## The arguments in memory -/

section Layout

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Build.X64 LeanVM.Protocol.Verifier
open ProverAsm.Model.Witness.Columns (fillChunk pageLog cellValues)
open ProverAsm.Model.Witness.Tables (TableKind FillCtx)
open ProverAsm.Statement (TablesAt TableDataAt tableRegions vtableRegions dispatchVtables tlsIndexRegions RodataSafe)
open ProverAsm.Contract.Layout

/-- The execution's `Trace`. **Changed since**: `VecAt` for `bytecode_count`, where today has `Vec32At`. Source: `ProverAsm/Contract/Layout/Build.lean`, `TraceAt`, at `eb503720c4`. -/
def TraceAt (d : DataMem) (a : BitVec 64) (tr : ProverAsm.Model.Witness.Tables.Trace) (bytecodeCount : Array Nat)
    (counts : Nat) : Prop :=
  RowsAt 24 XrowAt d a tr.xor ∧ RowsAt 24 XrowAt d (off a 32) tr.mul ∧ RowsAt 16 SrowAt d (off a 64) tr.set ∧
    RowsAt 24 DrowAt d (off a 96) tr.deref ∧ RowsAt 24 JrowAt d (off a 128) tr.jump ∧
    RowsAt 176 KrowAt d (off a 160) tr.keccak ∧
    (∃ p, VecAt d (off a 192) p bytecodeCount.size ∧
      ∀ i (h : i < bytecodeCount.size), U32At d (off p (4 * i)) bytecodeCount[i]) ∧
    UsizeAt d (off a 216) counts

/-- The execution holds the arguments, over the frozen `TraceAt`. Source: `ProverAsm/Contract/Layout/Build.lean`, `ExecAt`, at `eb503720c4`. -/
def ExecAt (d : DataMem) (e : BitVec 64) (a : BuildArgs) : Prop :=
  CellsAt d e a.mem a.pages a.pagesBuf ∧ UsizeAt d e a.pagesCap ∧
    UsizeAt d (off e 32) a.urCap ∧ UsizeAt d (off e 40) a.urBuf.toNat ∧ UsizeAt d (off e 48) 0 ∧
    TraceAt d (off e 56) a.trace a.bytecodeCount a.counts ∧ UsizeAt d (off e 280) a.cycles ∧
    UsizeAt d (off e 288) a.memUsed

/-- The arguments hold in `d`, over the frozen `TraceAt`. Source: `ProverAsm/Contract/Layout/Build.lean`, `BuildArgs.At`, at `eb503720c4`. -/
def BuildArgs.At (a : BuildArgs) (loc : BuildLoc) (m : MachineData) (d : DataMem) : Prop :=
  ExecAt d (loc.exec m) a ∧ ProgAt d (loc.program m) a.prog ∧ BlocksAt d (loc.blocks m) a.blocksBuf a.blocks ∧
    UsizeAt d (loc.blocks m) a.blocksCap ∧ LayoutAt d (loc.layout m) a.layout

/-- The build's entry state, over the frozen `TraceAt`. Source: `ProverAsm/Contract/Layout/Build.lean`, `BuildPre`, at `eb503720c4`. -/
def BuildPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (loc : BuildLoc) (a : BuildArgs)
    (m : MachineData) : Prop :=
  let ts := buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++
    keccakPaddingTables
  let vt := vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]
  let ro := tableRegions ts ++ vt ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
    (addrOf gPowersConst, 16), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (addrOf gPowTablesLabel, 56)]
  let rd := tableRegions ts ++ vt ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
    (addrOf gPowersConst, 16), (addrOf gPowTablesLabel, 56)]
  let rod := tableRegions ts ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize), (addrOf gPowersConst, 16)]
  let tbs := traceBlocks m.dmem (off (loc.exec m) 56)
  let rs := buildReads loc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ tbs ++ (vt ++ rod)
  let rw := buildReads loc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ tbs ++
    (vt ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)])
  let rot := tableRegions ts ++ [(addrOf gPowersConst, 16)]
  let pb := vecBlock m.dmem (off (loc.layout m) 72) 24
  m.df = false ∧ (rspOf m).toNat % 16 = 0 ∧
    FragmentFrame σ pool wp cell T sc S loc.frameBytes (loc.frame m ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads loc m ++ tbs ++
      (vt ++ rod) ++ [(addrOf gPowTablesLabel, 56)]) m (tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ∧
    RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ loc.liveIn m ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ ProverAsm.Runtime.WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    BuildArgs.At a loc m m.dmem ∧ (∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → BuildArgs.At a loc m d) ∧
    (∀ p, a.inputs p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧
      (InRange (rspOf m) loc.frameBytes p → InRange (loc.layout m) 208 p) ∧
      ¬ PoolLate σ pool wp T sc.tbs m.dmem p ∧ ¬ InRegions (sc.regions T) p ∧ GotApart p 1 ∧ ¬ InRegions ro p ∧
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 p) ∧
    (∀ b ∈ a.taken ++ tbs, b ∈ σ.live) ∧ RegionsRo σ m S rw rot ∧
    RegionsApart [(rspOf m, loc.frameBytes)] rs ∧
    ScratchPre T sc (rs ++ [(addrOf gPowTablesLabel, 56)] ++ gPowBlocks m.dmem) ∧
    TablesAt m S (ts ++ ProverAsm.Statement.Keccak.keccakFTables) ∧ ProverAsm.Statement.TranscriptTier.RcAt m.dmem ∧
    ProverAsm.Runtime.WordAt m.dmem (addrOf gPowersConst) 16 gPowersConstWord ∧ (addrOf gPowersConst).toNat % 16 = 0 ∧
    VtablesAt m.dmem buildJobVtables ∧ TableVtablesAt m.dmem ∧ VtablesAt m.dmem tableFillVtables ∧
    GPowInitVtableAt m.dmem ∧
    GPowTablesAt σ m.dmem ∧ OffStack m S (addrOf gPowTablesLabel) 56 ∧
    RegionsApart [(addrOf gPowTablesLabel, 56)] ((rspOf m, loc.frameBytes) :: rs) ∧
    PanicFree S (rd ++ sc.regions T) m ∧ RodataSafe σ pool wp T m.dmem ro ∧
    a.layout.placements.length = ProverAsm.Model.Layout.Verifier.nColumnsRs ∧
    (∀ c, 91 ≤ c → c < 116 → a.layout.placements.getD c none = none) ∧
    (∀ b ∈ gPowBlocks m.dmem, OffStack m S b.1 b.2) ∧
    RegionsApart (gPowBlocks m.dmem) ((rspOf m, loc.frameBytes) :: (rs ++ [(addrOf gPowTablesLabel, 56)])) ∧
    GotApart (addrOf gPowTablesLabel) 56 ∧ ShiftsFit a.layout ∧ TableVars a.layout ∧ CarveOk a.layout ∧
    BytecodeWindowFits a ∧ CountsBelowSpan a ∧ BytecodeCountsBelow a ∧ FillRodataPlaced ∧ RowsFitTaus a ∧
    BlocksOffPool σ pool wp T sc.tbs m.dmem (gPowBlocks m.dmem) ∧ BlocksOffPool σ pool wp T sc.tbs m.dmem tbs ∧
    Mapped m.dmem pb.1 pb.2 ∧ NoWrap pb.1 pb.2 ∧ (∀ p,
        InRange pb.1 pb.2 p → a.inputs p ∧ ¬ InRange (rspOf m) loc.frameBytes p) ∧
    keccakMinStepsLog ≤ a.layout.taus.toList.getD opKeccak 0 ∧ TablesBuilt m.dmem ∧ LayoutOff loc a m ∧
    HoleUnmapped m.dmem

/-- The invariant of the job of the bytecode counters. **Changed since**: `VecAt` for `bytecode_count`, where today has `Vec32At`. Source: `ProverAsm/Contract/Layout/BuildCallees.lean`, `CountersInv`, at `eb503720c4`. -/
def CountersInv (y : CountersEnv) (w n : Nat) (gpow : Array K) (bc : Array Nat) (d : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d y.data 8 y.e.toNat ∧ ProverAsm.Runtime.WordAt d y.e 8 y.e0.toNat ∧
    ProverAsm.Runtime.WordAt d (y.e + 8#64) 8 y.v.toNat ∧ ProverAsm.Runtime.WordAt d y.e0 8 y.f.toNat ∧
    ProverAsm.Runtime.WordAt d y.f 8 y.g.toNat ∧ ProverAsm.Runtime.WordAt d (y.f + 8#64) 8 y.h.toNat ∧
    ProverAsm.Runtime.WordAt d y.h 8 w ∧ ProverAsm.Runtime.WordAt d y.g 8 y.k.toNat ∧
    ProverAsm.Runtime.WordAt d y.k 8 y.gp.toNat ∧ ProverAsm.Runtime.WordAt d (y.k + 8#64) 8 y.tr.toNat ∧
    ChunksAt d y.v y.base w n ∧ 0 < w ∧ VecAt d y.gp y.gb gpow.size ∧ KsAt d y.gb gpow.toList ∧
    VecAt d (off y.tr 192) y.bb bc.size ∧ (∀ i (h : i < bc.size), U32At d (off y.bb (4 * i)) bc[i]) ∧
    ColumnsOut d [y.base] n (countersReads y gpow bc)

/-- The contract of the job of the bytecode counters, over the frozen `CountersInv`. Source: `ProverAsm/Contract/Layout/BuildCallees.lean`, `BytecodeCountersJobSpec`, at `eb503720c4`. -/
def BytecodeCountersJobSpec [Host] (rt : Runtime) (S off : Nat) (cell : BitVec 64) : Prop :=
  ∀ T tbs y vt w n gpow bc Ready, JobSpec rt S T tbs off (countersJob y.data vt w n) cell (CountersInv y w n gpow bc)
    (CountersJ y n gpow bc) Ready (wordsEff [y.base] w n fun _ i ↦ kWord (gpow.getD (bc.getD i 0) 0)) Eq
    (fun _ ↦ [])

/-- The context of a table's fill, over the frozen `TraceAt`. Source: `ProverAsm/Contract/Layout/BuildCallees.lean`, `FillCtxAt`, at `eb503720c4`. -/
def FillCtxAt (d : DataMem) (c : BitVec 64) (kind : TableKind) (a : FillArgs) : Prop :=
  (∃ pp, VecAt d c pp kind.padding.size ∧ KsAt d pp kind.padding.toList) ∧
    (∃ ta : BitVec 64, UsizeAt d (off c 24) ta.toNat ∧ TraceAt d ta a.trace a.bytecodeCount a.counts) ∧
    (∃ ma : BitVec 64, UsizeAt d (off c 32) ma.toNat ∧ CellsAt d ma a.mem a.pages a.pagesBuf) ∧
    (∃ gb : BitVec 64, UsizeAt d (off c 40) gb.toNat ∧ UsizeAt d (off c 48) a.gpow.size ∧ KsAt d gb a.gpow.toList) ∧
    (∃ pb : BitVec 64, UsizeAt d (off c 56) pb.toNat ∧ UsizeAt d (off c 64) a.prog.size ∧
      ∀ i (h : i < a.prog.size), OpAt d (off pb (48 * i)) a.prog[i]) ∧
    (∃ ib : BitVec 64, UsizeAt d (off c 72) ib.toNat ∧ UsizeAt d (off c 80) a.inputs.size ∧
      KsAt d ib a.inputs.toList) ∧
    UsizeAt d (off c 88) a.height

/-- The entry state of a table's fill, over the frozen `TraceAt`. Source: `ProverAsm/Contract/Layout/BuildCallees.lean`, `TableFillPre`, at `eb503720c4`. -/
def TableFillPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (kind : TableKind) (a : FillArgs)
    (m : MachineData) : Prop :=
  let ctx := reg m .rsi
  let gt := addrOf gPowTablesLabel
  let ws := a.regions ++ [(off ctx 96, 8)]
  let vt := vtableRegions (dispatchVtables tableFillVtables ++ [(gPowInitVtableLabel, 40)])
  let ro := tableRegions (tableFillTables ++ unwrittenCellTables) ++ vt ++ [(ProverAsm.Statement.TranscriptTier.rcAddr,
    ProverAsm.Statement.TranscriptTier.rcSize), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (gt, 56)]
  let rd := tableRegions (tableFillTables ++ unwrittenCellTables) ++ vt ++ [(ProverAsm.Statement.TranscriptTier.rcAddr,
    ProverAsm.Statement.TranscriptTier.rcSize), (gt, 56)]
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ ProverAsm.Runtime.WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ SelfAt m.dmem (reg m .rdi) kind ∧
    (reg m .rcx).toNat = kind.nCommittedColumns ∧ a.windows.length = kind.nCommittedColumns ∧
    (∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height) ∧
    FillCtxAt m.dmem ctx kind a ∧ WindowsAt m.dmem (reg m .rdx) a.windows ∧
    (∀ d, (∀ p, a.reads p → d.get? p = m.dmem.get? p) →
      FillCtxAt d ctx kind a ∧ WindowsAt d (reg m .rdx) a.windows) ∧
    (∀ p, a.reads p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRegions ws p ∧
      ¬ (DispatchReads pool wp T cell m.dmem p ∨ WorkerMem σ wp T sc.tbs m.dmem p) ∧
      ¬ InRegions (sc.regions T) p ∧ GotApart p 1 ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∧ ¬ InRange gt 56 p ∧
      ¬ InRegions (gPowBlocks m.dmem) p) ∧
    Regions σ m S (ws ++ vt) ∧ ScratchPre T sc (ws ++ vt) ∧
    TablesAt m S (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables) ∧
    ProverAsm.Statement.TranscriptTier.RcAt m.dmem ∧ VtablesAt m.dmem tableFillVtables ∧ GPowInitVtableAt m.dmem ∧
    GPowTablesAt σ m.dmem ∧ OffStack m S gt 56 ∧ RegionsApart [(gt, 56)] ws ∧ RegionsApart (gPowBlocks m.dmem) ws ∧
    (∀ b ∈ gPowBlocks m.dmem, OffStack m S b.1 b.2) ∧
    PanicFree S (ws ++ rd ++ sc.regions T) m ∧ RodataSafe σ pool wp T m.dmem ro ∧
    SharedApart σ S pool wp T cell sc (ws ++ [(gt, 56)] ++ vt) m []  -- ro = []: as `TableFillPre`

/-- The invariant of the job of a table's fill, over the frozen `TraceAt`. Source: `ProverAsm/Contract/Layout/BuildCallees.lean`, `FillInv`, at `eb503720c4`. -/
def FillInv [Kraken.Labels] (kind : TableKind) (y : FillEnv) (a : FillArgs) (tb : List (BitVec 64 × Nat))
    (d : DataMem) : Prop :=
  FillEnvAt d kind y a ∧ FillCtxAt d y.ctx kind a ∧
    (∀ d', (∀ p, a.reads p → d'.get? p = d.get? p) → FillCtxAt d' y.ctx kind a) ∧
    a.windows.length = kind.nCommittedColumns ∧ (∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height) ∧
    (∀ t ∈ tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables, TableDataAt d t) ∧
    ProverAsm.Statement.TranscriptTier.RcAt d ∧ GPowInitVtableAt d ∧ FillTables kind y a tb d ∧
    (∀ r ∈ fillEnvRegions kind y ++ fillRodata, NoWrap r.1 r.2) ∧
    (∀ p, FillReads kind y a p → (d.get? p).isSome) ∧
    (∀ p, InRegions (fillEnvRegions kind y ++ fillRodata) p ∨ a.reads p →
      ¬ InRange (addrOf gPowTablesLabel) 56 p) ∧
    ColumnsOut d ((fillCols kind a).map (·.1)) a.height [] ∧
    (∀ p, InRegions (fillColRegions kind a) p → ¬ FillReads kind y a p) ∧
    (kind = .keccak → 25 * a.height ≤ a.inputs.size) ∧
    ∀ p, InRegions (fillColRegions kind a) p → GotApart p 1

open ProverAsm.Layout.TableFill in
/-- The claims of the job of a table's fill, over the frozen `TraceAt`. Source: `ProverAsm/Layout/TableFill/Job.lean`, `FillClaimIn`, at `eb503720c4`. -/
def FillClaimIn [Host] (rt : Runtime) (Sd : Nat) (kind : TableKind) : Prop :=
  ∀ (T : Nat) (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (tb : List (BitVec 64 × Nat)) (cell : BitVec 64),
    ClaimRunIn rt Sd T (fillJob kind y.data vt a.height) cell (FillInv kind y a tb) (FillBytes kind y a tb) (fillEff kind a) (fillW kind a)
      (fun _ ↦ FillRd kind y a tb) AtStop

end Layout

/-! ## The linked file and the pool's places -/

section Image

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady DispatchRt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Prove.EntryImage

variable [Kraken.Labels]

/-- The linked addresses. **Changed since**: `groups`, where today has `GroupApart g`. Source: `ProverAsm/Contract/Prove/LoadedImage.lean`, `LinkOk`, at `eb503720c4`. -/
structure LinkOk (I : Image) : Prop where
  noWrap : ∀ r ∈ I.fixed ++ I.writable, NoWrap r.1 r.2
  got : ∀ r ∈ I.fixed ++ I.writable, GotApart r.1 r.2
  off : ∀ r ∈ I.fixed, ∀ w ∈ I.writable, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q
  align : ∀ a ∈ I.aligns, (addrOf a.1).toNat % a.2 = 0
  apart : ∀ a ∈ I.statics, ∀ b ∈ I.statics, a ≠ b → Apart (addrOf a.1) a.2 (addrOf b.1) b.2
  gotOff : ∀ r ∈ I.readOnly ++ I.tls.map (fun l ↦ (addrOf l, 16)), ∀ l ∈ I.got ++ I.weak,
    Apart r.1 r.2 (gotAddr l) 8
  tlsOff : ∀ l ∈ I.tls, ∀ r ∈ I.readOnly, Apart (addrOf l) 16 r.1 r.2
  groups : ∀ g ∈ I.groups,
    (tableRegions g.1 ++ g.2.map fun s : Label × Nat ↦ (addrOf s.1 + BitVec.ofNat 64 s.2, 8)).Pairwise
      fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2

/-- The addresses of the image, over the frozen `LinkOk`. Source: `ProverAsm/Contract/Prove/ColdStatics.lean`, `ImageLink`, at `eb503720c4`. -/
structure ImageLink (I : Image) (tb : BitVec 64) : Prop where
  link : LinkOk I
  cellsNoWrap : ∀ r ∈ I.cells tb, NoWrap r.1 r.2
  cellsGot : ∀ r ∈ I.cells tb, GotApart r.1 r.2
  cellsOff : ∀ r ∈ I.fixed ++ I.writable, ∀ c ∈ I.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q
  cellsApart : ∀ a ∈ I.locals, ∀ b ∈ I.locals, a ≠ b →
    ∀ q, InRange (tb + addrOf a.1) a.2 q → ¬ InRange (tb + addrOf b.1) b.2 q
  path : addrOf hrkPathError ≠ 0

/-- Where the pool and its threads are. **Changed since**: today has a fourth clause, `words`. Source: `ProverAsm/Contract/Prove/ReadyState.lean`, `PoolPlaces`, at `eb503720c4`. -/
structure PoolPlaces (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (d : DataMem) : Prop where
  start : StartApart σ T sc.tbs
  lines : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
    ¬ PoolMem pool wp T d q ∧ ∀ j, 0 < j → j < T → ¬ InRange (σ.thr j) threadBytes q
  cells : ∀ i, 0 < i → i < T → ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ PoolProg (sc.tbs 0) cell q

/-- The pool between two dispatches, over the frozen `PoolPlaces`. Source: `ProverAsm/Contract/Prove/ReadyState.lean`, `PoolWarm`, at `eb503720c4`. -/
def PoolWarm (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T pool wp cell sc d ∧
    (2 ≤ T → PoolPlaces σ T pool wp cell sc d) ∧ ∀ p, PoolMem pool wp T d p ∨ InRegions (sc.regions T) p ∨
      (∃ i < T, ThreadWord sc.tbs i p) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs p → M p ∧ ¬ Still tb d p

/-- The statics at a legal call, over the frozen `PoolPlaces`. Source: `ProverAsm/Contract/Prove/ReadyState.lean`, `ReadyState`, at `eb503720c4`. -/
structure ReadyState (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop where
  topology : ProverAsm.Runtime.WordAt d (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 ∨
    ∃ T < 2 ^ 64, TopologyAt T d
  pool : PoolCold σ tb cell off M d ∨ PoolWarm σ tb cell off M d
  starts : PoolStatics σ d
  tables : GPowTablesAt σ d
  tablesMem : ∀ p, InRegions (gPowBlocks d) p → M p
  panic : NoPanic d
  env : ProverAsm.Runtime.WordAt d (addrOf envLockLabel) 4 0
  random : RandomStatics d
  inTask : ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0
  thread : ∀ p, OwnThread tb cell off p → M p

/-- What a return leaves, over the frozen `PoolPlaces`. Source: `ProverAsm/Contract/Prove/ReadyState.lean`, `LeftReady`, at `eb503720c4`. -/
structure LeftReady (I : Image) (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop)
    (mr : MachineData) : Prop where
  run : RtAt rt σ mr.dmem
  ready : ReadyState σ tb cell off M mr.dmem
  safe : MemSafe I σ M
  file : FileAt I mr.dmem
  loader : LoaderAt I off mr
  image : ∀ r ∈ (I.fixed ++ I.writable) ++ I.cells tb, Mapped mr.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped mr.dmem

/-- The process after `POOL`'s setup, over the frozen `PoolPlaces`. Source: `ProverAsm/Contract/Prove/ColdPool.lean`, `SetUp`, at `eb503720c4`. -/
structure SetUp (I : Image) (rt : Runtime) (S : Nat) (σ σ' : RtState) (tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (T : Nat) (p wp : BitVec 64) (m m' : MachineData) : Prop where
  ready : PoolReady σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) m'.dmem
  places : PoolPlaces σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) m'.dmem
  src : ∀ q, PoolMem p wp T m'.dmem q ∨ InRegions ((setUpScratches σ' off line).regions T) q ∨ (∃ i < T, ThreadWord σ'.tls i q) ∨
    2 ≤ T ∧ LateOwn σ' T σ'.tls q → (InRange (scratchCell tb off) scratchCellBytes q ∨ InRange (tb + addrOf workerIdDtpoffLabel) 8 q) ∨
      InRange (lineBlock line).1 (lineBlock line).2 q ∨ ((σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q)
  main : σ'.tls 0 = tb
  run : RtAt rt σ' m'.dmem
  file : FileAt I m'.dmem
  loader : LoaderAt I off m'
  image : ∀ r ∈ imageRegions I tb, Mapped m'.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped m'.dmem
  std : StdUsable tb m'.dmem
  random : RandomStatics m'.dmem
  saved : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r
  kept : SetupKept S σ σ' tb (.static (poolLabel, 16) :: spawnObjs) m m'

end Image

/-! ## The clauses -/

section Clauses

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage
open Wave0.Runtime

/-- The state at directive 118, frozen words. -/
def BuildDispatchAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (tb : BitVec 64) (off : Nat) (hold rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  let cell := tb + addrOf workerIdDtpoffLabel
  let low := rspOf m - BitVec.ofNat 64 S
  let guarded := (low, S + 2888) :: rs
  RtPre rt S σ m ∧ StackOffLive σ low (S + 8) ∧
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m.dmem, b ∈ hold) ∧
    ∃ T < 2 ^ 64, TopologyAt T m.dmem ∧
      ((∃ line, ColdAt proveImage rt σ tb off line m ∧
        RegionsApart [(scratchCell tb off, scratchCellBytes), lineBlock line] guarded) ∨
       ∃ p wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T p wp cell sc m.dmem ∧
         (2 ≤ T → PoolPlaces σ T p wp cell sc m.dmem) ∧
         PoolPlacement σ T p wp cell sc m.dmem ∧
         ScratchPre T sc guarded ∧
         ProverAsm.Contract.Layout.BlocksOffPool σ p wp T sc.tbs m.dmem guarded)

/-- The runtime's part of the entry at directive 118, frozen words. -/
def P05BuildEntry [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ k σ (M : BitVec 64 → Prop) hold rs (st : MachineState),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 118) →
    let m := st.data
    let cell := tb + addrOf workerIdDtpoffLabel
    let low := rspOf m - BitVec.ofNat 64 S
    let guarded := (low, S + 2888) :: rs
    ImageLink proveImage tb → LeftReady proveImage rt σ tb cell off M m →
    (∃ T < 2 ^ 64, TopologyAt T m.dmem) →
    RtPre rt S σ m → StackOffLive σ low (S + 8) →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m.dmem, b ∈ hold) →
    (∀ q, InRegions guarded q → ¬ StartStatic q ∧ (M q → Still tb m.dmem q)) →
    (∀ T p wp sc, sc.tbs 0 = tb → sc.off = off → PoolReady σ T p wp cell sc m.dmem →
      PoolPlacement σ T p wp cell sc m.dmem) →
    BuildDispatchAt rt S σ tb off hold rs m

/-- The first setup of `POOL` in the build, frozen words. -/
def P05BuildColdSetup [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies → PoolInitSpec rt Si tb off → ImageLink proveImage tb →
  ∀ σ line T m,
    2 ≤ T → T < 2 ^ 64 → ColdAt proveImage rt σ tb off line m →
    SetupStack proveImage Si σ tb line m → TopologyAt T m.dmem →
    Eventually (step1 Host.exe) (fun last =>
      (last.pc = retOf m ∧ rspOf last.data = rspOf m + 8#64 ∧
        ∃ σ' p wp, SetUp proveImage rt Si σ σ' tb off line T p wp m last.data) ∨
      (ProverX64V3Clmul.DispKit.SetupStop last ∧
        ProverX64V3Clmul.DispKit.RunTo Host.exe ⟨m, Kraken.label! poolInitLabel⟩ last))
      ⟨m, Kraken.label! poolInitLabel⟩

/-- The placement of a new pool, frozen words. -/
def P05FreshPlacement [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ (e : Entry) σ σ' line T p wp (m m' : MachineData),
    ImageLink e.image tb → ColdAt e.image rt σ tb off line m →
    SetUp e.image rt S σ σ' tb off line T p wp m m' →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem, b ∈ σ.live) →
    (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q →
      ¬ InRegions (ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem) q) →
    PoolPlacement σ' T p wp (tb + addrOf workerIdDtpoffLabel)
      (setUpScratches σ' off line) m'.dmem

open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64 in
/-- The return of a table's fill, frozen words. -/
def P05TableFillReturn [Host] (rt : Runtime) (S Sw Sf Sd : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  S ≤ Sd → Sd ≤ Sw → S + 72464 ≤ Sf → 72464 + Sd + drainFrame ≤ Sf →
  MemSpecs rt rt.budget →
  ∀ v kind, (v, kind) ∈ tableKinds → FillClaimIn rt Sd kind →
  ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! v.fill)
      (fun m => TableFillPre rt Sf σ T p wp cell tb sc kind a m ∧ PoolPlacement σ T p wp cell sc m.dmem)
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

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame) in
open ProverX64V3Clmul.Runtime in
/-- The site where the segments' dispatch starts with no pool, over the frozen `LinkOk`. Source: `ProverX64V3Clmul/Execute/SegRun/Top/ColdWalk.lean`, `ColdSite`, at `eb503720c4`. -/
structure ColdSite [Kraken.Labels] (I : Image) (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) (σ : RtState) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (d : DataMem) : Prop where
  cold : ColdAt I c.rt σ tb off line (c.virt d)
  link : ImageLink I tb
  sub : setupImage.Sub I
  topo : TopologyAt c.threads d
  two : 2 ≤ c.threads
  lt : c.threads < 2 ^ 64
  rt : RtPre c.rt (c.S + segRunFrame) σ (c.virt d)
  stk : ∀ q, scratchRet c.m0 (c.S + segRunFrame) q →
    ¬ ProverAsm.Statement.Commit.X64.InRegions (imageRegions I tb) q ∧ ¬ InRange (lineBlock line).1 (lineBlock line).2 q

open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime ProverX64V3Clmul.Execute.SegRun.Top in
open ProverX64V3Clmul.Execute.SegmentsRun (code) in
open ProverX64V3Clmul.Pool.FinishCall (FrameFit RtReach) in
open ProverX64V3Clmul.Pool.SegRun (segJob SegOut) in
open ProverX64V3Clmul.Execute.WalkMem (walkFrame) in
open ProverX64V3Clmul.DispKit (ColdStop) in
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt) in
/-- **The types of `cold_setup` and `seg_cold`, over the site `Site`**: the two conjuncts of the frozen `P05ColdProgress`, with `Site` for `ColdSite`. The words are those of `eb503720c4`; `cold_setup` and `seg_cold` have `PoolInitEnds`
in the place of `DfKept` and `PoolInitSpec`.
It is a record: its premise `DfKept` is false of a process with glibc, so the text says nothing of one, and nothing may be built on it. -/
def ColdProgressWith [Host] (Site : Image → ProverX64V3Clmul.Execute.SegRun.Top.Ctx → RtState → BitVec 64 → Nat → BitVec 64 × Nat → DataMem → Prop) (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx, c.rt = rt →
    (∀ (I : Image) (σ : RtState) {Sd : Nat} {line : BitVec 64 × Nat} {d : DataMem} {k : Nat}, NativeRustcX64.Placed code k → DfKept → PoolInitSpec c.rt Si tb off →
      Site I c σ tb off line d → FrameFit (c.S + walkFrame) c.R → c.R.toNat % 16 = 0 → Si ≤ c.S + walkFrame → 8 ≤ c.S + walkFrame →
      WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0 → WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat →
      ∀ {st : MachineState}, st.pc = Host.addrOf (k + 2006) → reg st.data .rsp = c.R → st.data.df = false → st.data.dmem = d →
      Eventually (step1 Host.exe) (fun st' ↦ ColdStop st' ∨
        (st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
          (∀ o < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
          ∃ σ' p wp, PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
            (∀ q, PoolMem p wp c.threads st'.data.dmem q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
            (∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
              ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q) ∧
            SetupStep c (fun q ↦ PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem)) st) ∧
    ∀ (σ : RtState) (Sd : Nat) (line : BitVec 64 × Nat) (tbl : Option GPowHdr) (lv : List (BitVec 64 × Nat)) (d : DataMem) (I : Image) (k n : Nat),
      NativeRustcX64.Placed code k → DfKept → PoolInitSpec c.rt Si tb off → c.rt.budget ≤ Sd → Site I c σ tb off line d →
      FrameFit (c.S + walkFrame) c.R → c.R.toNat % 16 = 0 → Si ≤ c.S + walkFrame → Sd + drainFrame + 232 ≤ c.S + walkFrame →
      Sofar c σ lv tbl d → ColdHeld c σ tb line tbl lv d → DlogTableAt c.σ0 c.m0.dmem c.tb0 →
      (∀ q, PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q →
        c.E.writes c.m0 q ∧ ¬ TableMem tbl q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q) →
      (∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2) → (∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads) →
      WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0 → WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat →
      WordAt d (c.R + BitVec.ofNat 64 72) 8 n → ∀ {J Rd Wr : BitVec 64 → Prop} {Wc : Claim → BitVec 64 → Prop}
      {End : ProverX64V3Clmul.Execute.SegRun.Top.Ctx → PoolPlace → RtState → DataMem → MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop},
      (∀ pn P σ' l' d', Sofar (c.rebase σ' pn) σ' lv tbl d' → PoolSite (c.rebase σ' pn) P σ' l' tbl lv d' →
        (site (c.rebase σ' pn) P σ' l' d').JobPre (segJob n J Rd Wr Wc) ∧
          ∀ e, Kept d' e → SameOutside d' e (InRange (P.tbs 0 + addrOf inTaskDtpoffLabel) 1) →
            (site (c.rebase σ' pn) P σ' l' d').JobRuns c.rt (segJob n J Rd Wr Wc) 16 e (End (c.rebase σ' pn) P σ' d')) →
      ∀ {st : MachineState}, st.pc = Host.addrOf (k + 2006) → reg st.data .rsp = c.R → st.data.df = false → st.data.dmem = d →
      Eventually (step1 Host.exe) (fun st' ↦ ColdStop st' ∨ AtStop st' ∨
        (st'.pc = Host.addrOf (k + 2131) ∧ ∃ pn P σ1 l1 d1, (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧ Sofar (c.rebase σ1 pn) σ1 lv tbl d1 ∧
          PoolSite (c.rebase σ1 pn) P σ1 l1 tbl lv d1 ∧
          (∀ o < 2448, d1.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
          SegOut (site (c.rebase σ1 pn) P σ1 l1 d1) c.rt (segJob n J Rd Wr Wc) (End (c.rebase σ1 pn) P σ1 d1) (reg st.data .rbx) st'.data ∧
          ∃ σ' l' d2, RtReach c.threads P.p P.wp σ1 l1 d1 σ' l' st'.data.dmem ∧
            SameOutside d2 st'.data.dmem (InRange (site (c.rebase σ1 pn) P σ1 l1 d1).it 1) ∧
            (∃ m e, (site (c.rebase σ1 pn) P σ1 l1 d1).Near m.dmem ∧ rspOf m = c.R - 8#64 ∧ End (c.rebase σ1 pn) P σ1 d1 m e σ' l' ∧ Kept e d2 ∧
              SameOutside e d2 (InRange P.p poolBytes)) ∧
            ∀ {lv' tb'}, (∀ b ∈ lv', ¬ SiteNeeds (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) b) →
              (∀ q, TableMem tb' q → Quiet (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) q) → AtSite (c.rebase σ1 pn) P σ' l' tb' lv' st'.data.dmem)) st

/-- The first dispatch of the segments in a process with no pool, frozen: the types of `cold_setup` and `seg_cold` over the frozen `ColdSite`.
It is a record: its premise `DfKept` is false of a process with glibc, so the text says nothing of one, and nothing may be built on it. -/
def P05ColdProgress [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ColdProgressWith ColdSite rt S tb off

/-- The contracts of the runtime that a claim uses alone on the dispatcher's thread, frozen words.
It is a record: its premise `DfKept` is false of a process with glibc, so the text says nothing of one, and nothing may be built on it. -/
def P05ClaimLib [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  DfKept → Contracts rt rt.budget tb cell off →
  LoneLib rt tb ∧ ∀ (d₀ : DataMem), LoneLib (ProverX64V3Clmul.Runtime.holeRt rt d₀) tb

/-- The dispatches of the callers, frozen words. `P05SegmentFinishProgress` is the one of the package: its clause on `finish` has no longer the premise `DfKept`, which its proof does not use, so it asks for more than the
frozen one. -/
def P05Dispatch [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies →
  P05ColdProgress rt S tb off ∧ P05SegmentFinishProgress rt tb cell off

open ProverAsm.Contract.Layout in
/-- The pool over the build, frozen words. -/
def P05BuildProgress [Host] (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw →
    S ≤ Si → PoolInitSpec rt Si tb off → P05BuildColdSetup rt Si tb off →
    MemcpySpec rt Sm → P05HoleWait rt S Sw cell off → P05ClaimLib rt tb cell off →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    RustAllocSpec rt S →
    ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 24 8 true rt S →
    MemSpecs rt rt.budget → (∀ kind, FillClaimIn rt SdFill kind) →
    GPowersJobSpec rt Sj off cell → PadTailJobSpec rt Sj off cell → MemoryImageJobSpec rt Sj off cell →
    BytecodeCountersJobSpec rt Sj off cell → ProverAsm.Witness.X64.Lanes.LanesSpec rt Sl →
    ProverAsm.Statement.Keccak.LinearSpec → BlockLanesIntoSpec rt Sb → NCommittedSpec → PaddingSpec rt Sp →
    P05TableFillReturn rt S Sw Sf SdFill cell tb off → IpnsortSpec rt Ss →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
        (fun m => BuildPre rt Sbuild σ T p wp cell tb sc proveBuildLoc a m ∧
          PoolPlacement σ T p wp cell sc m.dmem)
        (fun m m' => ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0)

/-- The joined returns, frozen words. -/
def P05JoinedReturn [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  P05AppendReturn rt S Sw tb cell off ∧
  (∀ Sf Sd, P05TableFillReturn rt S Sw Sf Sd cell tb off) ∧
  (∀ Sbuild, S + 8 ≤ Sbuild → P05BuildProgress rt S Sw Sbuild tb cell off)

set_option linter.dupNamespace false in
/-- **P.05, frozen words.**
It is a record: its premise `DfKept` is false of a process with glibc, so the text says nothing of one, and nothing may be built on it. -/
def P05 [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  S ≤ Sw → cell = tb + addrOf workerIdDtpoffLabel → ScratchDtpoff off →
  RuntimeContracts rt S Sw tb cell off →
  P05Setup rt S tb off ∧ P05Wait rt S Sw cell off ∧ P05HoleWait rt S Sw cell off ∧
  P05ClaimLib rt tb cell off ∧ P05Dispatch rt S tb cell off ∧
  (∀ Sbuild, P05BuildEntry rt Sbuild tb off) ∧
  (∀ Si, S ≤ Si → P05BuildColdSetup rt Si tb off) ∧
  P05FreshPlacement rt S tb off ∧ P05PreservePlacement rt cell ∧
  P05JoinedReturn rt S Sw tb cell off

end Clauses

end

end Frozen.P05
