module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Runtime.Join
import ProverAsm.Heavy

/-!
# The build's start with a pool that is ready or not set up

`BuildPre` (`Contract/Layout/Build.lean`) asks that the pool is ready. At 118 of a small program's run with two threads
or more it is not
set up. The part of the build before the first dispatch does not use it, so its lemmas are stated over `BuildPreAt
cold`: the clauses of
`BuildPre`, with `PoolAtStart cold` in the place of `PoolReady`. Two numbers of threads: `threadsOf cold T`, which
`TOPOLOGY` counts, and `T`, the workers that exist.

`buildPre_iff`: for `cold = none` it is `BuildPre`, by definition. So the two texts agree.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Build.X64 LeanVM.Protocol.Verifier
open ProverAsm.Statement (TablesAt tableRegions vtableRegions dispatchVtables tlsIndexRegions RodataSafe)

@[expose] public section

/-- **The runtime's statics and the dispatcher in a process with no pool**, `TOPOLOGY` detected with `n` threads: the
dispatcher's
`WORKER_ID` and scratch, `POOL`'s bytes data memory, no panic. It says nothing of `POOL`'s `Once` word and of other
threads. -/
def NoPool [Kraken.Labels] (n : Nat) (σ : RtState) (cell : BitVec 64) (sc : Scratches) (d : DataMem) : Prop :=
  TopologyAt n d ∧ ProverAsm.Runtime.WordAt d cell 8 0 ∧ TlsScratch σ 1 sc.tbs sc.off sc.lines d ∧
    cell = sc.tbs 0 + addrOf workerIdDtpoffLabel ∧ NoWrap cell 8 ∧ Mapped d (addrOf poolLabel) poolStaticBytes ∧
    NoPanic d ∧ CellsGot 1 sc.tbs sc.off

/-- **The pool where the build starts**: `none`, it is ready (`PoolReady`); `some n`, it is not set up, with `n` threads
detected (`NoPool`), and one worker, the dispatcher (`T = 1`). -/
def PoolAtStart [Kraken.Labels] (cold : Option Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (d : DataMem) : Prop :=
  match cold with
  | none => PoolReady σ T pool wp cell sc d
  | some n => T = 1 ∧ NoPool n σ cell sc d

/-- The threads that `TOPOLOGY` counts: the pool's `T`, or, with no pool, the `n` detected. -/
def threadsOf (cold : Option Nat) (T : Nat) : Nat := cold.getD T

/-- **`BuildPre` for a pool that is ready or not set up**: its clauses, with `PoolAtStart cold` for `PoolReady`. -/
def BuildPreAt [Kraken.Labels] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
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
    RtPre rt S σ m ∧ PoolAtStart cold σ T pool wp cell sc m.dmem ∧ loc.liveIn m ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ ProverAsm.Runtime.WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64)
        8 0 ∧
    ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    a.At loc m m.dmem ∧ (∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.At loc m d) ∧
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

/-- **For a pool that is ready it is `BuildPre`.** -/
theorem buildPre_iff [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {loc : BuildLoc} {a : BuildArgs} {m : MachineData} :
    BuildPre rt S σ T pool wp cell tb sc loc a m ↔ BuildPreAt none rt S σ T pool wp cell tb sc loc a m := Iff.rfl

section
variable [Kraken.Labels] {cold : Option Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {d : DataMem}

/-- The scratches of the workers that exist. -/
theorem PoolAtStart.tls (h : PoolAtStart cold σ T pool wp cell sc d) : TlsScratch σ T sc.tbs sc.off sc.lines d := by
  cases cold with
  | none => exact h.1.2.2.2.1
  | some n =>
    obtain ⟨rfl, h⟩ := h
    exact h.2.2.1

/-- `TOPOLOGY` is detected. -/
theorem PoolAtStart.topo (h : PoolAtStart cold σ T pool wp cell sc d) : TopologyAt (threadsOf cold T) d := by
  cases cold with
  | none => exact h.1.1
  | some n => exact h.2.1

/-- `POOL`'s 12 bytes are data memory. -/
theorem PoolAtStart.mapped (h : PoolAtStart cold σ T pool wp cell sc d) : Mapped d (addrOf poolLabel) poolStaticBytes :=
    by
  cases cold with
  | none => exact h.1.2.2.2.2.2.2.2.1
  | some n => exact h.2.2.2.2.2.2.1

/-- No thread is panicking. -/
theorem PoolAtStart.noPanic (h : PoolAtStart cold σ T pool wp cell sc d) : NoPanic d := by
  cases cold with
  | none => exact h.1.2.2.2.2.2.2.2.2
  | some n => exact h.2.2.2.2.2.2.2.1

/-- The scratches' cells are apart from the GOT slots. -/
theorem PoolAtStart.cellsGot (h : PoolAtStart cold σ T pool wp cell sc d) : CellsGot T sc.tbs sc.off := by
  cases cold with
  | none => exact h.2.1
  | some n =>
    obtain ⟨rfl, h⟩ := h
    exact h.2.2.2.2.2.2.2

/-- There is a worker. -/
theorem PoolAtStart.pos (h : PoolAtStart cold σ T pool wp cell sc d) : 0 < T := by
  cases cold with
  | none =>
    obtain ⟨_, _, -, -, -, -, h1⟩ := h.1.1
    exact h1
  | some n =>
    obtain ⟨rfl, -⟩ := h
    exact Nat.one_pos

/-- The dispatcher's `WORKER_ID`. -/
theorem PoolAtStart.cellEq (h : PoolAtStart cold σ T pool wp cell sc d) :
    cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := by
  cases cold with
  | none => exact h.1.2.2.2.2.1
  | some n => exact h.2.2.2.2.1

/-- With two workers or more: the pool's facts. -/
theorem PoolAtStart.pre (h : PoolAtStart cold σ T pool wp cell sc d) (hT : 2 ≤ T) :
    PoolPre pool wp T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell σ d := by
  cases cold with
  | none => exact h.1.2.1 hT
  | some n => exact absurd (h.1 ▸ hT) (by decide)

/-- With two workers or more: the pool's blocks are live. -/
theorem PoolAtStart.live (h : PoolAtStart cold σ T pool wp cell sc d) (hT : 2 ≤ T) : PoolLive σ pool wp T d := by
  cases cold with
  | none => exact h.1.2.2.2.2.2.2.1 hT
  | some n => exact absurd (h.1 ▸ hT) (by decide)

/-- With two workers or more: `IN_TASK`, the threads and what they only read. -/
theorem PoolAtStart.last (h : PoolAtStart cold σ T pool wp cell sc d) (hT : 2 ≤ T) :
    ¬ LateMem σ T sc.tbs (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧ (∀ i, 0 < i → i < T → σ.tls i ≠ 0) ∧
      ∀ q, ThreadRo q → ¬ PoolMem pool wp T d q ∧ ¬ LateMem σ T sc.tbs q := by
  cases cold with
  | none => exact h.2.2.2 hT
  | some n => exact absurd (h.1 ▸ hT) (by decide)

/-- A thread-local byte of a worker is data memory and none of the runtime's. -/
theorem PoolAtStart.tlsByte (h : PoolAtStart cold σ T pool wp cell sc d) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : TlsByte sc i q) : (d.get? q).isSome ∧ ¬ σ.own q := by
  obtain ⟨h1, -, -, h4, -, h6, -⟩ := h.tls i hi
  rcases hq with hq | hq
  · exact ⟨BarFix.mapped h1.2.2.2.2.2.2.2.2.1 hq, (h4 q hq).1⟩
  · exact ⟨(h6 q hq).1, (h6 q hq).2.1⟩

/-- **With no pool the facts at the start hold later**, where the statics and the dispatcher's scratch are kept. -/
theorem noPool_same {n : Nat} {σ' : RtState} {l : Nat → BitVec 64 × Nat} {d1 : DataMem} (h : PoolAtStart (some n) σ T
    pool wp cell sc d)
    (htls : TlsScratch σ' T sc.tbs sc.off l d1)
    (hst : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
    InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (d.get? q).isSome → d1.get? q = d.get? q) :
    PoolAtStart (some n) σ' T pool wp cell { sc with lines := l } d1 := by
  have inR : ∀ (b : BitVec 64) {n i : Nat}, i < n → InRange b n (b + BitVec.ofNat 64 i) := fun b _ _ hi ↦ by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  obtain ⟨rfl, ht, hw, -, hc, hn, hp, hnp, hg⟩ := h
  exact ⟨rfl, ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ hst _ (.inl (inR _ hi))
      (ProverX64V3Clmul.Runtime.TopologyAt.mapped ht i hi),
    hw.of_agree fun i hi ↦ hst _ (.inr (.inr (.inl (inR _ hi)))) (hw.1 i hi), htls, hc, hn,
    fun i hi ↦ by rw [hst _ (.inr (.inl (inR _ hi))) (hp i hi)]; exact hp i hi,
    hnp.of_agree fun i hi ↦ hst _ (.inr (.inr (.inr (inR _ hi)))) (hnp.1 i hi), hg⟩

/-- Two workers or more: the pool is ready. -/
theorem PoolAtStart.two (h : PoolAtStart cold σ T pool wp cell sc d) (hT : 2 ≤ T) : cold = none := by
  cases cold with
  | none => rfl
  | some n =>
    obtain ⟨rfl, -⟩ := h
    exact absurd hT (by decide)

end

end

#guard_axioms buildPre_iff

end ProverAsm.Contract.Layout
