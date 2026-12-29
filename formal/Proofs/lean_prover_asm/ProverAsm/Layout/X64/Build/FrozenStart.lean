module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Layout.X64.Build.PoolStart

/-!
# The build's start with the frozen clause for the trace

`TraceAt8`, `ExecAt8`, `BuildArgs.At8` and `BuildPre8` have the text of the frozen base `eb503720c4`: the bytecode
counts' `Vec` at
offset `192` of the trace has a buffer aligned to `8` (`VecAt`). Ours asks for `4` (`Vec32At`), so it is weaker.

- `TraceAt8.toTraceAt`: the frozen clause gives ours;
- `BuildPre8.toAt`: the frozen start gives our `BuildPreAt none`, with the steps' lanes held.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Build.X64 LeanVM.Protocol.Verifier
open ProverAsm.Statement (TablesAt tableRegions vtableRegions dispatchVtables tlsIndexRegions RodataSafe)

@[expose] public section

/-- `TraceAt` of the frozen base: the bytecode counts' buffer is aligned to `8`. -/
def TraceAt8 (d : DataMem) (a : BitVec 64) (tr : ProverAsm.Model.Witness.Tables.Trace) (bytecodeCount : Array Nat)
    (counts : Nat) : Prop :=
  RowsAt 24 XrowAt d a tr.xor ∧ RowsAt 24 XrowAt d (off a 32) tr.mul ∧ RowsAt 16 SrowAt d (off a 64) tr.set ∧
    RowsAt 24 DrowAt d (off a 96) tr.deref ∧ RowsAt 24 JrowAt d (off a 128) tr.jump ∧
    RowsAt 176 KrowAt d (off a 160) tr.keccak ∧
    (∃ p, VecAt d (off a 192) p bytecodeCount.size ∧
      ∀ i (h : i < bytecodeCount.size), U32At d (off p (4 * i)) bytecodeCount[i]) ∧
    UsizeAt d (off a 216) counts

/-- `ExecAt` with `TraceAt8`. -/
def ExecAt8 (d : DataMem) (e : BitVec 64) (a : BuildArgs) : Prop :=
  CellsAt d e a.mem a.pages a.pagesBuf ∧ UsizeAt d e a.pagesCap ∧
    UsizeAt d (off e 32) a.urCap ∧ UsizeAt d (off e 40) a.urBuf.toNat ∧ UsizeAt d (off e 48) 0 ∧
    TraceAt8 d (off e 56) a.trace a.bytecodeCount a.counts ∧ UsizeAt d (off e 280) a.cycles ∧
    UsizeAt d (off e 288) a.memUsed

/-- `BuildArgs.At` with `TraceAt8`. -/
def BuildArgs.At8 (a : BuildArgs) (loc : BuildLoc) (m : MachineData) (d : DataMem) : Prop :=
  ExecAt8 d (loc.exec m) a ∧ ProgAt d (loc.program m) a.prog ∧ BlocksAt d (loc.blocks m) a.blocksBuf a.blocks ∧
    UsizeAt d (loc.blocks m) a.blocksCap ∧ LayoutAt d (loc.layout m) a.layout

/-- **The frozen `BuildPre`**: `BuildPre` with `BuildArgs.At8`. -/
def BuildPre8 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (loc : BuildLoc) (a : BuildArgs)
    (m : MachineData) : Prop :=
  let ts := buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables
      ++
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
    FragmentFrame σ pool wp cell T sc S loc.frameBytes
      (loc.frame m ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads loc m ++ tbs ++ (vt ++ rod) ++
        [(addrOf gPowTablesLabel, 56)]) m (tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ∧
    RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ loc.liveIn m ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ ProverAsm.Runtime.WordAt m.dmem
        (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    a.At8 loc m m.dmem ∧ (∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.At8 loc m d) ∧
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

end

public section

/-- **The frozen clause for the trace gives ours.** -/
theorem TraceAt8.toTraceAt {d : DataMem} {x : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat}
    {n : Nat}
    (h : TraceAt8 d x tr bc n) : TraceAt d x tr bc n := by
  obtain ⟨h0, h1, h2, h3, h4, h5, ⟨p, ⟨cap, c0, c1, c2, c3, c4, c5, c6⟩, hb⟩, hn⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, ⟨p, ⟨cap, c0, c1, c2, c3, c4, c5, by omega⟩, hb⟩, hn⟩

theorem BuildArgs.At8.toAt {a : BuildArgs} {loc : BuildLoc} {m : MachineData} {d : DataMem}
    (h : a.At8 loc m d) : a.At loc m d :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1.toTraceAt, h.1.2.2.2.2.2.2⟩, h.2⟩

/-- **The frozen start gives ours**: `BuildPre`. -/
theorem BuildPre8.toPre [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {loc : BuildLoc} {a : BuildArgs} {m : MachineData}
        (h : BuildPre8 rt S σ T pool wp cell tb sc loc a m) :
    BuildPre rt S σ T pool wp cell tb sc loc a m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hA, hdet, h⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hA.toAt, fun d hd ↦ (hdet d hd).toAt, h⟩

/-- **The frozen start is `BuildPreAt none`, with the steps' lanes held.** -/
theorem BuildPre8.toAt [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {loc : BuildLoc} {a : BuildArgs} {m : MachineData}
        (h : BuildPre8 rt S σ T pool wp cell tb sc loc a m) :
    BuildPreAt none rt S σ T pool wp cell tb sc loc a m ∧ a.LanesHeld := buildPre_iff.1 h.toPre

end

#guard_axioms TraceAt8.toTraceAt
#guard_axioms BuildPre8.toAt

end ProverAsm.Contract.Layout
