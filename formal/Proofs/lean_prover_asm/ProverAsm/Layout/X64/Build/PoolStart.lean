module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Contract.Layout.PoolAtStart
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The build's start with a pool that is ready or not set up

`BuildPre` (`Contract/Layout/Build.lean`) asks that the pool is ready. At 118 of a small program's run with two threads
or more it is not
set up. The part of the build before the first dispatch does not use it, so its lemmas are stated over `BuildPreAt
cold`: the clauses of
`BuildPre`, with `PoolAtStart cold` in the place of `PoolReady`. Two numbers of threads: `threadsOf cold T`, which
`TOPOLOGY` counts, and `T`, the workers that exist.

A second difference: the steps' lanes. The fragment frees their block at 2022. A dispatch after that can set the pool
up, and the pool can lie in that block. The proof then goes on from a new start, whose memory has the pool, and there
the lanes can no longer be read. That start has the arguments `BuildArgs.freeLanes`, with the null address for the
buffer. `BuildPreAt` asks for the lanes only of arguments that hold them (`BuildArgs.LanesHeld`).

`buildPre_iff`: `BuildPre` is `BuildPreAt none` together with `LanesHeld`.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Build.X64 LeanVM.Protocol.Verifier
open ProverAsm.Statement (TablesAt tableRegions vtableRegions dispatchVtables tlsIndexRegions RodataSafe)

@[expose] public section

/-- **The arguments hold the steps' lanes**: the `Blocks`' buffer has an address. A `Vec`'s pointer is never null, also
not that of an empty `Vec`. So the null address stands for a buffer that the fragment has freed (`BuildArgs.freeLanes`).
`a.blocks` is still the value that the witness is made of. -/
def BuildArgs.LanesHeld (a : BuildArgs) : Prop := a.blocksBuf ≠ 0

/-- **The arguments after the fragment has freed the steps' lanes**: the null address for the buffer, and capacity `0`,
so that `a.taken` lists no block for it. The capacity alone cannot say it: a `Vec` that holds nothing has capacity `0`
too, and an empty `Blocks` may have a buffer. -/
def BuildArgs.freeLanes (a : BuildArgs) : BuildArgs := { a with blocksBuf := 0, blocksCap := 0 }

/-- **The arguments in `d`**, as `BuildArgs.At`, but the steps' lanes and their capacity only if they are held. In each
case the `Blocks`' 24 bytes are data memory, and hold the count of the lanes, at most `2^57`. -/
def BuildArgs.AtStart (a : BuildArgs) (loc : BuildLoc) (m : MachineData) (d : DataMem) : Prop :=
  ExecAt d (loc.exec m) a ∧ ProgAt d (loc.program m) a.prog ∧
    (Mapped d (loc.blocks m) 24 ∧ UsizeAt d (off (loc.blocks m) 16) a.blocks.size ∧ a.blocks.size ≤ 2 ^ 57 ∧
      (a.LanesHeld → BlocksAt d (loc.blocks m) a.blocksBuf a.blocks)) ∧
    (a.LanesHeld → UsizeAt d (loc.blocks m) a.blocksCap) ∧ LayoutAt d (loc.layout m) a.layout

/-- **`BuildPre` for a pool that is ready or not set up**: its clauses, with `PoolAtStart cold` for `PoolReady`. Two
clauses are of arguments that hold the steps' lanes only (`LanesHeld`): the lanes in memory (`AtStart`), and that the
arguments are determined by the bytes `inputs`. The null address stands for a block that the fragment has freed: no
`Vec` has it, and capacity `0` would also be that of an empty `Vec`, whose header is still read.
What a user of such a start loses: after 2022 the lanes cannot be read from memory. -/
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
    a.AtStart loc m m.dmem ∧ (a.LanesHeld → ∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.At loc m d) ∧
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

/-- The `Blocks`' 24 bytes are data memory. -/
theorem blocksHeader_mapped {d : DataMem} {x buf : BitVec 64} {bs : Array KeccakState} (h : BlocksAt d x buf bs) :
    Mapped d x 24 := by
  obtain ⟨⟨cap, h0, h8, h16, -⟩, -⟩ := h
  have w0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).1
  have w8 := (ProverAsm.Bus.X64.wordAt_of_usizeAt h8).1
  have w16 := (ProverAsm.Bus.X64.wordAt_of_usizeAt h16).1
  intro i hi
  by_cases h1 : i < 8
  · exact w0 i h1
  by_cases h2 : i < 16
  · have := w8 (i - 8) (by omega)
    rwa [off, add_ofNat_add, show 8 + (i - 8) = i by omega] at this
  · have := w16 (i - 16) (by omega)
    rwa [off, add_ofNat_add, show 16 + (i - 16) = i by omega] at this

/-- Arguments in memory hold their lanes: a `Vec`'s pointer is not null. -/
theorem BuildArgs.At.lanesHeld {a : BuildArgs} {loc : BuildLoc} {m : MachineData} {d : DataMem} (h : a.At loc m d) :
    a.LanesHeld := by
  obtain ⟨-, -, ⟨⟨_, -, -, -, -, -, hp, -⟩, -⟩, -⟩ := h
  exact hp

/-- Arguments in memory, their freed blocks live, are a start's arguments. -/
theorem BuildArgs.At.atStart {a : BuildArgs} {loc : BuildLoc} {m : MachineData} {d : DataMem} {σ : RtState}
    (hA : a.At loc m d) (hla : LiveApart σ d) (hlv : ∀ b ∈ a.taken, b ∈ σ.live) : a.AtStart loc m d := by
  have hs : a.blocks.size ≤ 2 ^ 57 := by
    obtain ⟨⟨cap, h0, -, -, hle, -⟩, -⟩ := hA.2.2.1
    have e : cap = a.blocksCap :=
      (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt hA.2.2.2.1).2
    by_cases hz : a.blocksCap = 0
    · omega
    · have hm : (a.blocksBuf, 200 * a.blocksCap) ∈ σ.live :=
        hlv _ (by simp [BuildArgs.taken, hz])
      have := (hla.2.2 _ hm).2.2.2.1
      simp only at this
      omega
  obtain ⟨⟨_, -, -, h16, -⟩, -⟩ := id hA.2.2.1
  exact ⟨hA.1, hA.2.1, ⟨blocksHeader_mapped hA.2.2.1, h16, hs, fun _ ↦ hA.2.2.1⟩, fun _ ↦ hA.2.2.2.1, hA.2.2.2.2⟩

/-- A start's arguments that hold their lanes are arguments in memory. -/
theorem BuildArgs.AtStart.toAt {a : BuildArgs} {loc : BuildLoc} {m : MachineData} {d : DataMem}
    (h : a.AtStart loc m d) (hL : a.LanesHeld) : a.At loc m d :=
  ⟨h.1, h.2.1, h.2.2.1.2.2.2 hL, h.2.2.2.1 hL, h.2.2.2.2⟩

/-- **`BuildPre` is the start with a pool that is ready, for arguments that hold the steps' lanes.** So `BuildPreAt
none`
alone does not say that the lanes are in memory. After the fragment has freed them, at 2022, no part of the build can
read them, and a start there does not claim them. -/
theorem buildPre_iff [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {loc : BuildLoc} {a : BuildArgs} {m : MachineData} :
    BuildPre rt S σ T pool wp cell tb sc loc a m ↔
      BuildPreAt none rt S σ T pool wp cell tb sc loc a m ∧ a.LanesHeld := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hA, hdet, h12, h13, h⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hA.atStart h4.2.2.1 fun b hb ↦ h13 b (List.mem_append_left _ hb), fun _ ↦ hdet, h12, h13, h⟩,
      hA.lanesHeld⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hA, hdet, h⟩, hL⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hA.toAt hL, hdet hL, h⟩

end

#guard_axioms buildPre_iff

end ProverAsm.Contract.Layout
