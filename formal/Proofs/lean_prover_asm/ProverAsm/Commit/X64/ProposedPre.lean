module

public import ProverAsm.Commit.X64.RegionsRo

/-! CHECK ONLY, GENERATED from `statement.diff`: the four preconditions with the proposed text, under new names. -/

@[expose] public section

namespace ProverAsm.Statement.Commit.X64.Proposed

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit

def StandardPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (dim : Nat) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) nttBytes ∧ TablesAt m S standardTables ∧
    RegionsRo σ m S [(reg m .rdi, nttBytes)] (tableRegions standardTables) ∧
    (reg m .rsi).toNat = dim ∧ 1 ≤ dim ∧ dim ≤ 63

def TransformPre [Kraken.Labels] (exe : Executable) (rt : Runtime) (S Ss : Nat) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) :
    Prop :=
  let k := a.blockLog T
  let blk := blockRows a.N a.start a.numNtts k a.lane
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ j.Ready a.firstRow a.windowRows k blk m.dmem ∧
  (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ i < 8 * (a.windowRows * a.numNtts), ¬ J (off a.w i)) ∧
  (∀ i < a.windowRows / 2 ^ k, j.Fits k (a.firstRow + i * 2 ^ k) (2 ^ k * a.numNtts) m.dmem) ∧
  TablesAt m S transformTables ∧ VtablesAt m.dmem transformVtables ∧
  ∃ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N ∧
    reg m .rdx = a.win ∧ WindowAt m.dmem a.win a.w (a.windowRows * a.numNtts) a.numNtts a.firstRow ∧
    (reg m .rcx).toNat = a.start ∧ 1 ≤ a.start ∧ a.start ≤ a.N ∧ a.N ≤ 63 ∧
    (a.windowRows = 2 ^ a.N ∨ a.windowRows = 2 ^ (a.N - 1) ∧ RebuildsFromLanes T a.N a.numNtts a.start) ∧
    a.firstRow % a.windowRows = 0 ∧
    a.firstRow + a.windowRows ≤ 2 ^ a.N ∧
    reg m .r8 = a.src ∧ UsizeAt m.dmem a.src 3 ∧ UsizeAt m.dmem (off a.src 8) a.msgPtr.toNat ∧
    UsizeAt m.dmem (off a.src 16) a.msg.length ∧ UsizeAt m.dmem (off a.src 24) a.nLanes ∧
    KsAt m.dmem a.msgPtr a.msg ∧ a.msg.length = a.nLanes * 2 ^ (a.N - a.start) ∧ 0 < a.nLanes ∧
    a.nLanes ≤ a.numNtts ∧
    reg m .r9 = a.sink.data ∧ a.sink.data ≠ 0 ∧ Mapped m.dmem (off (rspOf m) 8) 8 ∧
    stackArg m 1 = a.sink.vtable.toNat ∧
    VtableSlotAt m.dmem a.sink.vtable vtableCall a.sink.entry ∧
    Mapped m.dmem (reg m .rdi) 48 ∧
    RegionsRo σ m S (a.regions (reg m .rdi) (reg m .rsi) ev tb) (tableRegions transformTables) ∧
    ScratchPre T sc (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables) ∧
    PanicFree S (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions transformTables ++ [(TranscriptTier.panicCountAddr, 8)]) ∧
    SharedApart σ S pool wp T cell sc (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables) m ∧
    (∀ p, DispatchReads pool wp T cell m.dmem p → ¬ J p) ∧
    SinkAdmissible exe rt Ss a.sink j a.firstRow k blk σ T sc cell (a.blockEff j k) j.Same
      (j.Ready a.firstRow a.windowRows k blk) j.Inv J H (a.claimReady j k)
      (fun p ↦ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p)
      (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables ++ sc.regions T)
      (a.windowRows / 2 ^ k) ∧
    HeapReads J H ∧ HeapPre S σ T sc.tbs sc.off sc.lines H m ∧
    (∀ i < 8 * (a.windowRows * a.numNtts), ∀ b ∈ H m.dmem, ¬ InRange b.1 b.2 (off a.w i)) ∧
    ∀ p, RtMem σ T sc.lines m.dmem p → j.Fresh p

def RowsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (N start numNtts : Nat) (lane : Nat → Array K) (msg : List K)
    (positions : List Nat) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
  ∃ ev tb, NttAt m.dmem (reg m .rsi) ev tb N ∧
    CodewordAt m.dmem (reg m .rdx) N start numNtts lane msg ∧
    (reg m .r8).toNat = msg.length ∧ KsAt m.dmem (reg m .rcx) msg ∧
    stackArg m 1 = positions.length ∧ 0 < positions.length ∧
    (∀ i (h : i < positions.length), UsizeAt m.dmem (off (reg m .r9) (8 * i)) positions[i]) ∧
    positions.Pairwise (· ≤ ·) ∧ (∀ q ∈ positions, q < 2 ^ N) ∧ 0 < numNtts ∧ N ≤ 63 ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ Mapped m.dmem (off (rspOf m) 8) 8 ∧ TablesAt m S runLayersTables ∧
    VtablesAt m.dmem rowsVtables ∧
    RodataSafe σ pool wp T m.dmem (tableRegions runLayersTables ++ [(TranscriptTier.panicCountAddr, 8)]) ∧
    RegionsRo σ m S (rowsRegions m msg.length positions.length ev tb N) (tableRegions runLayersTables) ∧
    ScratchPre T sc (rowsRegions m msg.length positions.length ev tb N ++ tableRegions runLayersTables) ∧
    PanicFree S (rowsRegions m msg.length positions.length ev tb N ++ tableRegions runLayersTables ++
      sc.regions T) m ∧
    SharedApart σ S pool wp T cell sc (rowsRegions m msg.length positions.length ev tb N ++
      tableRegions runLayersTables) m

def CommitPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (loc : CommitLoc) (msg : List K) (m : MachineData) : Prop :=
  let logN := loc.logN m; let ρ := loc.rate m
  let rs := (loc.msg m, 8 * msg.length) :: loc.results m ++ tableRegions commitTables ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]
  let rw := (loc.msg m, 8 * msg.length) :: loc.results m ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]
  m.df = false ∧ (rspOf m).toNat % 16 = 0 ∧
  FragmentFrame σ pool wp cell T sc S loc.frameBytes (rs ++ loc.frame m) m ∧
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ loc.liveIn m ∧ TablesAt m S commitTables ∧
    VtablesAt m.dmem (commitVtables ++ transformVtables) ∧ ClaimOnceVtableAt m.dmem ∧ TranscriptTier.RcAt m.dmem ∧
    KsAt m.dmem (loc.msg m) msg ∧ loc.msgLen m = msg.length ∧ 6 < logN ∧ 1 ≤ ρ ∧ logN - 6 + ρ ≤ 57 ∧
    (∃ nLanes, msg.length = nLanes * 2 ^ (logN - 6) ∧ 1 ≤ nLanes ∧ nLanes ≤ 64) ∧
    RegionsRo σ m S rw (tableRegions commitTables) ∧ (∀ r ∈ loc.results m, Mapped m.dmem r.1 r.2) ∧
    (∀ r ∈ loc.frame m, Mapped m.dmem r.1 r.2) ∧ RegionsApart (loc.frame m) rs ∧
    ScratchPre T sc (rs ++ loc.frame m) ∧ PanicFree S (rs ++ loc.frame m ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions commitTables ++
      vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
      [(TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize)]) ∧
    HoleUnmapped m.dmem

end ProverAsm.Statement.Commit.X64.Proposed
