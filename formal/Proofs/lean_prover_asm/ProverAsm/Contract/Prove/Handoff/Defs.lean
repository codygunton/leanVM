module

public import ProverAsm.Commit.X64.Ood.Entry.FromDrop
public import ProverAsm.Contract.Bus.LayoutDrop
public import ProverAsm.Contract.Prove.ColdEnv
public import ProverAsm.Contract.Prove.ColdStatics
public import ProverAsm.Contract.Prove.RunRows
public import ProverAsm.Contract.Prove.TranscriptAnnounce
public import ProverAsm.Runtime.DispatchRt
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# The states of the build in `cpu::prove_execution`: its start (118), its window (1856) and its end (2656, 2658)

- `Entry`: the start of the build;
- `WindowAt`: the allocated window of the `KECCAK` state;
- `PacketAt`: what the commitment takes over from the build, before and after the trace's drop;
- `BuildStop`, `AllocationStop`: the stops;
- `WindowCut`, `PacketCuts`, `EndCut`: the run's cuts with these states.

The definitions prove nothing. The runs are in `WindowRun.lean`, `PacketRun.lean` and `FromEntry.lean`.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open LeanVM.Protocol.Verifier
open ProverAsm.Contract.Bus.Callees (LayoutAt)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove (RunRows rowCounts)
open ProverAsm.Contract.Prove.EntryImage (ColdAt FileAt ImageLink LoaderAt PoolPlaces PoolStopIn PoolStopInOf proveImage)
open ProverAsm.Contract.Transcript (piBytes sizesOf)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul

@[expose] public section

/-- **The transcript's seed**: the public input's address in the frame, the 32 bytes of the program's digest at `program + 184`, and the 48 bytes of the public input's
digest. -/
def SeedAt (x : ProverAsm.Statement.Input) (program publicInput : BitVec 64)
    (m : MachineData) : Prop :=
  frameWord m 472 = publicInput.toNat ∧
    BytesAt m.dmem (program + 184#64)
      (LeanVM.Protocol.KeccakHash.digestBytes (fiatShamirIv (bytecodeWords x.prog))) ∧
    BytesAt m.dmem publicInput (piBytes (publicInputDigest x.input))

/-- **The pool is off the scratches and off `TABLES`**: what a dispatch and a worker read, the threads' own blocks, and the buffers. -/
def PoolPlacementAt [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (d : DataMem) : Prop :=
  (∀ q, DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q → ¬ InRegions (sc.regions T) q) ∧
    (2 ≤ T → StartApart σ T sc.tbs) ∧
    (∀ i < T, ∀ q, TlsByte sc i q → ¬ InRange (addrOf gPowTablesLabel) 56 q) ∧
    ∀ q, InRegions (gPowBlocks d) q →
      ¬ (DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q) ∧ ¬ InRegions (sc.regions T) q

/-- **The state of the pool for a dispatch**, with the regions `rs` of the caller off it: no pool yet and a known topology, or a pool that is ready. -/
def DispatchAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64)
    (tlsOff : Nat) (rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  let callers := (rspOf m - BitVec.ofNat 64 S, S + 2888) :: rs
  (∃ T line, T < 2 ^ 64 ∧ TopologyAt T m.dmem ∧ ColdAt proveImage rt σ tb tlsOff line m ∧
    RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line] callers) ∨
  ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ T < 2 ^ 64 ∧
    PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧
    (2 ≤ T → PoolPlaces σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem) ∧
    PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧
    ScratchPre T sc callers ∧ BlocksOffPool σ pool wp T sc.tbs m.dmem callers

/-- **The image's objects are mapped**, off the runtime and off the live blocks. -/
def ImageOff [Kraken.Labels] (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  ∀ r ∈ proveImage.fixed ++ proveImage.writable ++ proveImage.cells tb,
    Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q

/-- **The start of the build at directive 118**: the arguments `a` are those of a run of `x.prog` with the memory `img` and the steps `steps`; the layout is the model's; the
runtime, the frame, the image, the pool and the seed are as the caller leaves them. `hold`: the blocks that the caller keeps, among them the program's and `TABLES`' buffers. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64)
    (tlsOff : Nat) (x : ProverAsm.Statement.Input) (publicInput : BitVec 64)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) : Prop where
  rows : RunRows x.prog img steps a
  layout : a.layout = ProverAsm.Model.Layout.layoutOf x.prog.logSize κ (rowCounts x.prog img steps)
  admitted : a.layout.shape.mu ≤ Whir.maxLogStack
  args : a.At proveBuildLoc m m.dmem
  argsStable : ∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.At proveBuildLoc m d
  layoutOff : LayoutOff proveBuildLoc a m
  counts : CountsBelowSpan a
  spanBound : a.run.span < 2 ^ 60
  bytecodeCounts : BytecodeCountsBelow a
  bytecodeCountSize : a.bytecodeCount.size = a.prog.size
  liveIn : proveBuildLoc.liveIn m
  rate : (reg m .r13).toNat = x.rho ∧ 1 ≤ x.rho ∧ x.rho ≤ 4
  seed : SeedAt x (proveBuildLoc.program m) publicInput m
  seedBounds : NoWrap (proveBuildLoc.program m + 184#64) 32 ∧ NoWrap publicInput 48
  seedOff : ∀ q, InRegions [(proveBuildLoc.program m + 184#64, 32), (publicInput, 48)] q →
    ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ¬ Fragment.InFrag m 2888 q ∧
    ¬ InRegions (proveImage.writable ++ proveImage.cells tb) q ∧
    (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
  frame : OwnFrame σ 2888 m
  stackOffLive : StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8)
  align : (rspOf m).toNat % 16 = 0
  df : m.df = false
  runtime : RtPre rt S σ m
  dispatcher : σ.tls 0 = tb
  link : ImageLink proveImage tb
  file : FileAt proveImage m.dmem
  fillsPlaced : FillRodataPlaced
  powersConst : ProverAsm.Runtime.WordAt m.dmem (addrOf gPowersConst) 16 gPowersConstWord ∧
    (addrOf gPowersConst).toNat % 16 = 0
  loader : LoaderAt proveImage tlsOff m
  image : ImageOff σ tb m
  imageOffFrame : RegionsApart (proveImage.fixed ++ proveImage.writable ++ proveImage.cells tb)
    [(rspOf m - BitVec.ofNat 64 S, S + 2888)]
  hole : HoleUnmapped m.dmem
  tables : GPowTablesAt σ m.dmem
  inTask : ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  owned : ∀ b ∈ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold, b ∈ σ.live
  holdOff : RegionsApart hold (a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
  programOwned : vecBlock m.dmem (proveBuildLoc.program m) 48 ∈ hold
  tablesOwned : ∀ b ∈ gPowBlocks m.dmem, b ∈ hold
  frameOff : RegionsApart [(rspOf m, 2888)] (buildReads proveBuildLoc m ++ a.taken ++
    traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
  regions : Regions σ m S
    (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem
      (off (proveBuildLoc.exec m) 56))
  inputsOff : ∀ p, a.inputs p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧
    (InRange (rspOf m) 2888 p → InRange (proveBuildLoc.layout m) 208 p)
  dispatch : DispatchAt rt S σ tb tlsOff
    (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem
      (off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (publicInput, 48)]) m

/-- The shape of the `KECCAK` witness: the model's, for the layout's rows. -/
def shape (a : BuildArgs) : ProverAsm.Model.KeccakGkr.Witness.Shape :=
  ⟨ProverAsm.Model.Witness.Columns.nStepsLog a.blocks.size, keccakDepth⟩

/-- The address of the `KECCAK` state in the stack's buffer, from the frame. -/
def stateBase (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (frameWord m 1680)

/-- The address of the stack's buffer, from the frame. -/
def stackBase (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (frameWord m 448)

/-- **The window at 1856**, before the `KECCAK` state's writer runs: the stack's buffer is allocated, the state's words lie in it at the layout's place, mapped, aligned and off
the blocks and all other columns; and the lanes' blocks are as at the start. The buffer's content is not specified. -/
def WindowAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ₀ σ : RtState) (tb : BitVec 64)
    (tlsOff : Nat) (a : BuildArgs) (m₀ m : MachineData) : Prop :=
  let sh := shape a
  let q := stackBase m
  let p := stateBase m
  let words := sh.slots * sh.n
  let qLen := frameWord m 904
  let rs := (p, 8 * words) :: (if a.blocksCap = 0 then [] else [(a.blocksBuf, 200 * a.blocksCap)])
  ShiftsFit a.layout ∧ TableVars a.layout ∧ BytecodeWindowFits a ∧ RowsFitTaus a ∧
    sh.Valid ∧ sh.nLog = a.layout.taus.toList.getD opKeccak 0 ∧
    a.blocks.size = a.trace.keccak.size ∧ a.blocks.size ≤ sh.n ∧
    (a.blocks.size + 511) / 512 ≤ sh.nBlocks ∧ rspOf m = rspOf m₀ ∧
    RtPre rt S σ m ∧ OwnFrame σ 2888 m ∧
    (∀ r ∈ rs, OffStack m S r.1 r.2 ∧ Apart r.1 r.2 (rspOf m) 2888) ∧
    DispatchAt rt S σ tb tlsOff rs m ∧
    frameWord m 912 = a.blocksBuf.toNat ∧ frameWord m 1256 = a.blocksCap ∧
    frameWord m 1336 = a.blocks.size ∧ a.blocks.size ≤ a.blocksCap ∧
    (∀ i (hi : i < a.blocks.size) l (hl : l < 25),
      ProverAsm.Runtime.WordAt m.dmem (off a.blocksBuf (200 * i + 8 * l))
        8 (a.blocks[i][l]).toNat) ∧
    (a.blocksCap > 0 → (a.blocksBuf, 200 * a.blocksCap) ∈ σ.live) ∧
    ProverAsm.Model.Witness.Columns.committedLen a.layout.shape.mu a.layout.shape.nLanes = some qLen ∧
    (q, 8 * qLen) ∈ σ.live ∧ (q, 8 * qLen) ∉ σ₀.live ∧ 8 * qLen ≤ 2 ^ 63 - 8 ∧
    frameWord m 232 = words ∧ frameWord m 304 = sh.depth ∧ frameWord m 296 = sh.nLog ∧
    (reg m .rbp).toNat = sh.n ∧ (reg m .rbx).toNat = sh.nBlocks ∧
    (reg m .r15).toNat = (a.blocks.size + 511) / 512 ∧
    NoWrap p (8 * words) ∧ Mapped m.dmem p (8 * words) ∧ p.toNat % 8 = 0 ∧
    (a.blocks.size > 0 → Apart p (8 * words) a.blocksBuf (200 * a.blocks.size)) ∧
    ∃ pl : Placement, a.layout.placements.getD qkeccak none = some pl ∧
      p = off q (8 * pl.index) ∧
      words ≤ 2 ^ pl.variableCount ∧ pl.index + 2 ^ pl.variableCount ≤ qLen ∧
      (words < 2 ^ pl.variableCount → Apart p (8 * words)
        (off p (8 * words)) (8 * (2 ^ pl.variableCount - words))) ∧
      ∀ c (other : Placement), c ≠ qkeccak → a.layout.placements.getD c none = some other →
        Apart p (8 * words) (off q (8 * other.index)) (8 * 2 ^ other.variableCount)

/-- **A failed allocation**, not a capacity that overflows. -/
def AllocationStop [Host] (st : MachineState) : Prop :=
  AtAllocFailure st ∧ Host.refuses ∧
    (st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → reg st.data .rdi ≠ 0)

/-- **The stops of the build** from its start `entry`: a failed allocation; or, with no pool at the start and two threads or more, a stop inside the pool's setup that this run
calls (`PoolStopIn`): the setup has not returned. `Si`: a stack for which the setup meets its contract, so that its return is one that `PoolStopIn` sees. -/
def BuildStopOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (k : Nat) (tb : BitVec 64) (tlsOff : Nat) (entry : MachineData) (st : MachineState) : Prop :=
  AllocationStop st ∨
    (PoolUninit entry.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T entry.dmem) ∧
      ∃ Si, PoolInitSpec rt Si tb tlsOff ∧ PoolStopInOf Ep (ProverX64V3Clmul.Runtime.holeRt rt entry.dmem) Si tb tlsOff ⟨entry, Host.addrOf (k + 118)⟩ st)

/-- **`BuildStopOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev BuildStop [Host] (rt : Runtime) (k : Nat) (tb : BitVec 64) (tlsOff : Nat) (entry : MachineData) (st : MachineState) : Prop :=
  BuildStopOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨entry, Host.addrOf (k + 118)⟩) rt k tb tlsOff entry st

/-- **`TABLES` is built**: its header and its buffers, with the `Once` complete. -/
def ProgramPowersAt [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  GPowTablesAt σ d ∧ ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0

/-- **`TABLES` stays**, if it was built: the same header, buffers and bytes. -/
def PowersKept [Kraken.Labels] (σ : RtState) (d d' : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0 →
    ProgramPowersAt σ d' ∧ TablesBuilt d' ∧ gPowBlocks d' = gPowBlocks d ∧
    ∀ q, InRegions ((addrOf gPowTablesLabel, 56) :: gPowBlocks d) q → d'.get? q = d.get? q

/-- **The state after the build**, at 2656 and at 2658: the witness's stack `w.q` as the commitment's message, the layout, the pool, the image and the runtime for the calls that
follow. `freed`: the trace's blocks before its drop, none after it. -/
def PacketAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (a : BuildArgs)
    (hold freed : List (BitVec 64 × Nat)) (entry window : MachineData)
    (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (w : ProverAsm.Model.Witness.Columns.StackWitness) (m : MachineData) : Prop :=
  let layout := frameAt m 1896
  let msg := w.q.toList
  let p := stackBase window
  let cap := frameWord window 904
  let cell := tb + addrOf workerIdDtpoffLabel
  let owned := witnessBlocks m.dmem (proveBuildLoc.witness m) ++
    layoutBlocks a.layout m.dmem layout ++ gPowBlocks m.dmem ++ hold
  rspOf m = rspOf entry ∧ m.df = false ∧ RtPre rt S σ m ∧
    σ.tls 0 = tb ∧ sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ T < 2 ^ 64 ∧
    PoolReady σ T pool wp cell sc m.dmem ∧ (2 ≤ T → PoolPlaces σ T pool wp cell sc m.dmem) ∧
    PoolPlacementAt σ T pool wp cell sc m.dmem ∧
    FragmentFrame σ pool wp cell T sc S 2888 [] m [] ∧
    ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    FileAt proveImage m.dmem ∧ LoaderAt proveImage tlsOff m ∧ ImageOff σ tb m ∧ HoleUnmapped m.dmem ∧
    GPowTablesAt σ m.dmem ∧ PowersKept σ entry.dmem m.dmem ∧
    TablesApart S T wp sc freed m ∧
    (∀ b ∈ owned, b ∈ σ.live) ∧
    (∀ q, InRegions hold q → m.dmem.get? q = entry.dmem.get? q) ∧
    proveCommitLoc.msg m = p ∧ p ≠ 0 ∧ (p, 8 * cap) ∈ σ.live ∧ frameWord m 1824 = cap ∧
    OffStack m S p (8 * cap) ∧ Apart p (8 * cap) (rspOf m) 2888 ∧
    (∀ q, InRange p (8 * cap) q →
      ¬ PoolLate σ pool wp T sc.tbs m.dmem q ∧ ¬ InRegions (sc.regions T ++ gPowBlocks m.dmem) q) ∧
    proveCommitLoc.msgLen m = msg.length ∧ msg.length = cap ∧ ProverAsm.Statement.Commit.KsAt m.dmem p msg ∧
    LayoutAt m.dmem layout a.layout ∧ proveCommitLoc.logN m = a.layout.shape.mu ∧
    frameWord m 2000 = a.layout.shape.nLanes ∧ frameWord m 920 = 2 ^ 63 - 8 ∧
    RegsAt proveBuildLoc.regs entry m ∧ SlotsAt (proveBuildLoc.slots entry) m.dmem ∧
    sizesOf m = ([a.mem.len.log2] ++ a.layout.rows.toList ++ [x.rho]).map (BitVec.ofNat 64) ∧
    SeedAt x (proveBuildLoc.program entry) pi m ∧
    LateIn S σ freed (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)
      (vecBlock m.dmem (frameAt m 1968) 24).1 a.layout.placements.length pi m

/-- **The build's end (2656) and the trace's drop (2658)**: the witness is the one that the model builds from `a`, and the drop frees the trace's blocks and nothing else. A run
from 2656 that does not reach 2658 is at a failed allocation. -/
abbrev EndCut [Host] (rt : Runtime) (S k : Nat) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m cut : MachineData) (stop : MachineState) : Prop :=
  ∃ σb T pool wp sc chunk w, 0 < chunk ∧
    ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
    TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
    let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
    freed = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ∧
    PacketAt rt S σb tb tlsOff x pi a hold freed m cut T pool wp sc w stop.data ∧
    (ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
    LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
    Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
    Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
      (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd, σd.live = freed.foldl List.erase σb.live ∧
        PacketAt rt S σd tb tlsOff x pi a hold [] m cut T pool wp sc w ret.data ∧
        (ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
        witnessBlocks ret.data.dmem (proveBuildLoc.witness m) = witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
        layoutBlocks a.layout ret.data.dmem (frameAt m 1896) = layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
        gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem)) stop

/-- **The window of the build's run** from the start `m`: at 1856 with `WindowAt`, or a stop. -/
abbrev WindowCut [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs)
    (m : MachineData) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m st.data) ∨ BuildStop rt k tb tlsOff m st

/-- **The cuts of the build's run** from the start `m`: at 1856 with `WindowAt`; from there at 2009 with the model's `KECCAK` state in the window; from there at 2656 with
`EndCut`; or a stop on the way. -/
abbrev PacketCutsOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  BuildStopOf Ep rt k tb tlsOff m cut ∨ (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
    Eventually (step1 Host.exe) (fun joined ↦ BuildStopOf Ep rt k tb tlsOff m joined ∨ (joined.pc = Host.addrOf (k + 2009) ∧
      ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data) (keccakInputsOf a.blocks (shape a).n).toList ∧
      Eventually (step1 Host.exe) (fun stop ↦ BuildStopOf Ep rt k tb tlsOff m stop ∨
        (stop.pc = Host.addrOf (k + 2656) ∧ EndCut rt S k tb tlsOff x pi hold a m cut.data stop)) joined)) cut)

/-- **`PacketCutsOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev PacketCuts [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  PacketCutsOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S k σ tb tlsOff x pi hold a m cut

end

end ProverAsm.Contract.Prove.Handoff
