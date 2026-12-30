import Bridge.ProverX64V3Clmul.Code.Execute.TraceTraceTrace
import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
import Bridge.ProverX64V3Clmul.Code.Isa.ProgramGPow
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure0
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure05
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKFromIter
import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
import Bridge.ProverX64V3Clmul.Code.Keccak.WitnessXor
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto
import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure0
import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure22
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure23
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure24
import Bridge.ProverX64V3Clmul.Code.Witness.Closure2Closure2
import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure2
import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure3Closure0
import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure0
import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure02
import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure03
import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure04
import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure05
import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure3Closure0
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns
import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns2
import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns3
import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns4
import Bridge.ProverX64V3Clmul.Code.Witness.TableNCommittedColumns5
import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding
import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding2
import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding3
import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding4
import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding5
import ProverAsm.Commit.X64.Ood.Entry.FromDrop
import ProverAsm.Contract.Bus.LayoutDrop
import ProverAsm.Contract.Prove.ColdStatics
import ProverAsm.Contract.Prove.RunRows
import ProverAsm.Contract.Prove.TranscriptAnnounce
import ProverAsm.Contract.Sort.Hole
import ProverAsm.Runtime.DispatchRt
import ProverX64V3Clmul.Runtime.HoleRt
import ProverX64V3Clmul.Runtime.SetupStop
import ProverAsm.Contract.Prove.WarmStart
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Layout.X64.Build.Back.StateWindow
import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Contract.Prove.WarmDrop
import ProverAsm.Contract.Prove.WarmBuild
import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Contract.Prove.WindowBack
import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Contract.Prove.ColdReturn
import ProverAsm.Bus.X64.Fams.F
import ProverAsm.Contract.Prove.ColdStart
import ProverAsm.Bus.X64.Sort.IpnP.Closed
import ProverAsm.Contract.Prove.ColdWindow
import ProverAsm.Contract.Prove.BuildEnds
import ProverAsm.Contract.Prove.SharedBase
-- FILE FrozenBuildFz

























































/-! Open v14 x86v3clmul proof targets, against b9b-fix `eb503720c4897d7c43a75ccde9d79b9d0f2e727f`.
The pre-writer cut is taken from a-u9b `b4d08bfc2f1cf44d9e7dcaac3560fe0e3fb0bead`
(`Layout/X64/Build/S3Cut.lean`, `cD3`). Directive indices are relative to the pinned code,
not ELF byte offsets. No `BuildPre`, `BuildSpec`, `WitnessAt`, or `TablesBuilt` is an
entry hypothesis. `BuildPre` on b9b-fix requires both a ready pool and built tables. -/

namespace ProverAsm.Wave0.Build

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open LeanVM.Protocol.Verifier
open ProverAsm.Contract.Bus.Callees (LayoutAt)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove (RunRows rowCounts)
open ProverAsm.Contract.Prove.EntryImage (ColdAt FileAt ImageLink LoaderAt PoolPlaces proveImage)
open ProverAsm.Contract.Transcript (piBytes sizesOf)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

open ProverX64V3Clmul

/-- P.02 code inventory through P.09's pre-writer cut. Includes the actual
sort closure and helpers, reserve/grow, powers and padding jobs, and the
padding-block transpose and linear kernel. Runtime callees have `Calls`
contracts at their own labels, not replacement code in this list. -/
def windowCode : List (List Directive) :=
  [Pool.Closure0Closure0.code, Runtime.ReserveCore.code, Runtime.FinishGrowCore.code, Isa.RustcRustAlloc.code,
    Witness.SplitStackClosure1Closure0.code, Witness.SplitStackClosure1Closure02.code,
    Witness.SplitStackClosure1Closure03.code, Witness.SplitStackClosure1Closure04.code,
    Witness.SplitStackClosure1Closure05.code, Witness.SplitStackClosure3Closure0.code,
    KeccakGkr.WitnessBlockLanesInto.code, KeccakGkr.Closure0Closure1.code,
    Keccak.WitnessXor.code]

/-- P.02/P.10 code inventory beyond 1856. The writer trampoline is also the
direct serial callee at 2008. ARITH is used twice with different receivers.
The table count/padding/fill slot targets are those in `tableVtables`. -/
def finishCode : List (List Directive) :=
  [KeccakGkr.RunClosure1Closure0.code, KeccakGkr.Closure1Closure1.code,
    Witness.TableNCommittedColumns.code, Witness.TableNCommittedColumns2.code,
    Witness.TableNCommittedColumns3.code, Witness.TableNCommittedColumns4.code,
    Witness.TableNCommittedColumns5.code, Witness.TablePadding.code, Witness.TablePadding2.code,
    Witness.TablePadding3.code, Witness.TablePadding4.code, Witness.TablePadding5.code,
    Witness.TableFill.code, Witness.TableFill2.code, Witness.TableFill3.code, Witness.TableFill4.code,
    Witness.TableFill5.code, Witness.Closure0Closure2.code, Witness.Closure0Closure22.code,
    Witness.Closure0Closure23.code, Witness.Closure0Closure24.code, Witness.Closure2Closure2.code,
    Witness.Closure5Closure2.code, Witness.Closure5Closure3Closure0.code,
    Field.F64Inv.code, Field.Gf264Frobenius.code, Verifier.FieldClmul.code, Keccak.Keccak256KeccakF.code,
    Isa.ProgramGPow.code, Isa.FieldKClosure0.code, Isa.FieldKClosure05.code, Isa.FieldKFromIter.code]

/-- P.02 supplies concrete placement of each of the named pinned bodies. -/
def CodePlaced [Host] (codes : List (List Directive)) : Prop :=
  ∀ code ∈ codes, ∃ k, Placed code k

/-- P.08/P.10 transcript seed projection from the actual program and caller's
public-input pointer. These are the same byte equations as `TranscriptSeedBytesAt`
in Return.lean; restated here so the draft can be checked against the B cache alone. -/
def SeedAt (x : ProverAsm.Statement.Input) (program publicInput : BitVec 64)
    (m : MachineData) : Prop :=
  frameWord m 472 = publicInput.toNat ∧
    BytesAt m.dmem (program + 184#64)
      (LeanVM.Protocol.KeccakHash.digestBytes (fiatShamirIv (bytecodeWords x.prog))) ∧
    BytesAt m.dmem publicInput (piBytes (publicInputDigest x.input))

/-- P.05's `PoolPlacement` projections, against the same scratch lines,
worker reads, and existing TABLES buffers. Kept as a structural predicate
here so this leaf remains checkable without compiling another Wave 0 draft. -/
def PoolPlacementAt [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (d : DataMem) : Prop :=
  (∀ q, DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q → ¬ InRegions (sc.regions T) q) ∧
    (2 ≤ T → StartApart σ T sc.tbs) ∧
    (∀ i < T, ∀ q, TlsByte sc i q → ¬ InRange (addrOf gPowTablesLabel) 56 q) ∧
    ∀ q, InRegions (gPowBlocks d) q →
      ¬ (DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q) ∧ ¬ InRegions (sc.regions T) q

/-- P.04/P.05: ownership outside the runtime's mapped objects and workers.
The cold case has only the dispatcher's TLS scratch. The warm case excludes
the full scratch and late-worker footprint of the actual topology. -/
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

/-- P.04's loaded regions remain mapped, not aliased by the allocator.
`FileAt` separately fixes the byte and vtable contents. -/
def ImageOff [Kraken.Labels] (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  ∀ r ∈ proveImage.fixed ++ proveImage.writable ++ proveImage.cells tb,
    Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q

/-- P.09/P.10 relation at 118. The preceding `Eventually` should *produce* an
`Entry` on each admitted branch, not be asked to reach one prechosen complete
state. P.08b's `BuildExecutionInputs` / `ReplayRows` supply the byte relation,
run fields, counters, exclusive span bound, and layout of the accepted
`LayoutOfFragOk` branch. `BuildAdmissionFrame` carries the physical frame, seed
and held blocks; P.05's `BuildDispatchAt` separates them from the runtime
footprint even with a cold `POOL` and an already-ready `TOPOLOGY`. -/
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
  owned : ∀ b ∈ a.taken ++ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold, b ∈ σ.live
  holdOff : RegionsApart hold (a.taken ++ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56))
  programOwned : vecBlock m.dmem (proveBuildLoc.program m) 48 ∈ hold
  tablesOwned : ∀ b ∈ gPowBlocks m.dmem, b ∈ hold
  frameOff : RegionsApart [(rspOf m, 2888)] (buildReads proveBuildLoc m ++ a.taken ++
    traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56))
  regions : Regions σ m S
    (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem
      (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56))
  inputsOff : ∀ p, a.inputs p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧
    (InRange (rspOf m) 2888 p → InRange (proveBuildLoc.layout m) 208 p)
  dispatch : DispatchAt rt S σ tb tlsOff
    (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem
      (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (publicInput, 48)]) m

/-- P.04/P.05 call obligations through the pre-writer cut. `Sr` is the actual
runtime budget used by `LoneLib`. The 136 bytes are the reserve/`finish_grow`
frames, and 1408 covers the padding transpose's frame and call slot.
`sort` is the proof-side `ipnsort_hole` supplier on the placed sort, not an
external primitive. P.05 `P05HoleWait` supplies the same drain contract on the
runtime extended with unmapped hole bytes, not on arbitrary runtimes. -/
structure Calls [Host] (rt : Runtime) (S Sr Ss Sd Si : Nat) (tb : BitVec 64) (tlsOff : Nat) : Prop where
  libBudget : Sr = rt.budget
  reserveStack : Sr + 136 ≤ S
  sortStack : Ss + 8 ≤ S
  drainStack : Sd + drainFrame + 8 ≤ S
  setupStack : Si + 8 ≤ S
  paddingStack : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S
  drainBudget : rt.budget ≤ Sd + drainFrame
  drainMin : 40 ≤ Sd
  df : DfKept
  malloc : MallocSpec rt Sr
  calloc : CallocSpec rt Sr
  realloc : ReallocSpec rt Sr
  aligned : PosixMemalignSpec rt Sr
  free : FreeSpec rt Sr
  copy : MemcpySpec Sr
  moveBytes : MemmoveSpec Sr
  set : MemsetSpec Sr
  cmp : Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre Sr m ∧ m.df = false)
    (fun m m' ↦ BcmpPost Sr m m' ∧ m'.df = false)
  tls : TlsGetAddrSpec rt Sr tb
  tlsPlt : PltJmp "__tls_get_addr"
  cxa : CxaThreadAtexitSpec rt Sr
  wake : FutexWakeSpec Sr
  topology : TopologyInitSpec rt Si tb
  pool : PoolInitSpec rt Si tb tlsOff
  once : OnceCallSpec rt Si
  sort : ∀ d₀, ProverAsm.Contract.Sort.IpnsortHoleSpec (ProverX64V3Clmul.Runtime.holeRt rt d₀) Ss
  drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) tlsOff
  drainHole : ∀ d₀, DrainSpecMachine (ProverX64V3Clmul.Runtime.holeRt rt d₀) Sd
    (tb + addrOf workerIdDtpoffLabel) tlsOff

/-- P.10's additional stack inequalities from `build_2009`, `BuildStacks`,
`back_run` and the five table-fill bodies. The 72464-byte KECCAK fill frame
also sits above calls to a cold initializer and its wake. The confined
KECCAK worker's own sufficient stack still has to be proved; 4312 is the
largest established fill worker addition, not a claim about that open job. -/
structure FinishStacks (rt : Runtime) (S Sr Sd Si S2 Sm : Nat) : Prop where
  workerBudget : rt.budget ≤ S2
  linear : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328
  claim : S2 + 2728 ≤ Sd
  job : Sd + 768 ≤ S
  memoryCopy : Sm + 488 ≤ S
  fillClaim : rt.budget + 4312 ≤ Sd
  fillDrain : 72464 + Sd + drainFrame + 8 ≤ S
  fillLib : Sr + 72464 + 8 ≤ S
  fillInit : Si + 72464 + 8 ≤ S

/-- P.09/C9.01 stride: Rust `keccak::shape` and `Shape::new`; the block size is
512 even for zero or fewer than 512 live inputs. Layout supplies the same log. -/
def shape (a : BuildArgs) : ProverAsm.Model.KeccakGkr.Witness.Shape :=
  ⟨ProverAsm.Model.Witness.Columns.nStepsLog a.blocks.size, keccakDepth⟩

/-- P.09 physical destination and its backing stack at directive 1856, before the
writer consumes the slice (`S3Cut.w3L`, `w3`, `cD3`). -/
def stateBase (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (frameWord m 1680)
def stackBase (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (frameWord m 448)

/-- P.09/C9.01 consumer projection, from `split_stack` and `Blocks::place`: the
real state prefix of the actual allocation, not an independently chosen buffer.
`Mapped` plus live allocator ownership is the write-capacity notion here. The
same stack allocation contains the spare slots; they are not writer capacity.
The lane bytes are specified, the destination's bytes are not. -/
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
      ProverAsm.Runtime.WordAt m.dmem (ProverAsm.Statement.Commit.off a.blocksBuf (200 * i + 8 * l))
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
      p = ProverAsm.Statement.Commit.off q (8 * pl.index) ∧
      words ≤ 2 ^ pl.variableCount ∧ pl.index + 2 ^ pl.variableCount ≤ qLen ∧
      (words < 2 ^ pl.variableCount → Apart p (8 * words)
        (ProverAsm.Statement.Commit.off p (8 * words)) (8 * (2 ^ pl.variableCount - words))) ∧
      ∀ c (other : Placement), c ≠ qkeccak → a.layout.placements.getD c none = some other →
        Apart p (8 * words) (ProverAsm.Statement.Commit.off q (8 * other.index)) (8 * 2 ^ other.variableCount)

/-- Decision 14(c)'s allocation cut, with capacity overflow excluded from
`raw_vec::handle_error`. The PC and discriminant do not by themselves certify
same-run allocation failure; the runtime producer must discharge that gate. -/
def AllocationStop [Kraken.Labels] (st : MachineState) : Prop :=
  AtAllocFailure st ∧
    (st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → reg st.data .rdi ≠ 0)

/-- P.05's existing named setup-stop scope on initially cold `POOL`, in
addition to the guarded allocation cut. Tie the stop to a real POOL
initializer reached from this build entry; TOPOLOGY was already detected.
The inner setup stop is not a classification of the OS failure. -/
def BuildStop [Host] (k : Nat) (entry : MachineData) (st : MachineState) : Prop :=
  AllocationStop st ∨
    (PoolUninit entry.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T entry.dmem) ∧
      ProverX64V3Clmul.DispKit.SetupStop st ∧
      ∃ setup : MachineData,
        ProverX64V3Clmul.DispKit.RunTo Host.exe
          ⟨entry, Host.addrOf (k + 118)⟩ ⟨setup, Kraken.label! poolInitLabel⟩ ∧
        ProverX64V3Clmul.DispKit.RunTo Host.exe ⟨setup, Kraken.label! poolInitLabel⟩ st)

/-- P.09, supplies C9.01. On the linked build path from 118, produce the actual
state window at 1856, with no hypothesis that the writer has returned. The
zero-row route still has the 512-row floor, so it takes the padding-block branch
(1828) and reaches 1856. Full cases with no padding bypass 1828, not 1856;
`S3Step.c3B_step` and the padding-free edge explicitly converge at `cD3`.
Zero, partial, and full inputs include 0, 1, 512 and 1024 rows. At 1025 rows
one of four blocks is entirely padding, so this nonempty case also takes 1828.
`BuildStop` scopes the runtime alternatives without treating a stop as a
returning case or as failure provenance. -/
def P09 [Host] : Prop :=
  ∀ (rt : Runtime) (S Sr Ss Sd Si k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
    Placed Prove.CpuProveExecution.code k → CodePlaced windowCode →
    Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m st.data) ∨ BuildStop k m st)
      ⟨m, Host.addrOf (k + 118)⟩

/-- P.06's `IsaTablesReady`, carried by P.08b's `ProgramPowersPreserved`.
`Shim.ProgramNew.ProgramNewPost`'s success arm, proved by `program_new_spec_all`,
contains the exact COMPLETE word. This is distinct from the pool and from
bounded_dlog's table. -/
def ProgramPowersAt [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  GPowTablesAt σ d ∧ ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0

/-- P.10 preserves the same published table header and live buffers when the
producer initialized them. `GPowTablesAt` without COMPLETE need not imply
initialization: a build may never call the `g_pow` fallback. -/
def PowersKept [Kraken.Labels] (σ : RtState) (d d' : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0 →
    ProgramPowersAt σ d' ∧ TablesBuilt d' ∧ gPowBlocks d' = gPowBlocks d ∧
    ∀ q, InRegions ((addrOf gPowTablesLabel, 56) :: gPowBlocks d) q → d'.get? q = d.get? q

/-- P.10/C5.01 at 2656 and 2658. `LateIn` carries the real transcript's inputs
and placements read by `committed_size`; the message and owners match the
P.09 allocation. `freed` is the live trace footprint before drop, and `[]`
after. Even after the drop we require `FileAt`, `LoaderAt`, the runtime's hole
and the frame for the returned allocator and pool, not those at entry. -/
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
    FragmentFrame σ pool wp cell T sc S 2888 [] m ∧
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

/-- P.10 target shape. `prepared = true` consumes the upstream constructor
receipt and demands completed powers unconditionally at both successful
handoffs. The core preservation relation also states what happens when only
`GPowTablesAt` is known. `prepared` is not a machine flag or runtime choice. -/
def BuildReturn [Host] (prepared : Bool) : Prop :=
  ∀ (rt : Runtime) (S Sr Ss Sd Si S2 Sm k drop : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
    Placed Prove.CpuProveExecution.code k → CodePlaced (windowCode ++ finishCode) →
    Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
    FinishStacks rt S Sr Sd Si S2 Sm → MemcpySpec Sm → (prepared = true → ProgramPowersAt σ m.dmem) →
    Placed Execute.TraceTraceTrace.code drop → Sr + 56 ≤ S →
    Eventually (step1 Host.exe) (fun cut ↦ BuildStop k m cut ∨
      (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
        Eventually (step1 Host.exe) (fun joined ↦ BuildStop k m joined ∨
          (joined.pc = Host.addrOf (k + 2009) ∧
            ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data)
              (keccakInputsOf a.blocks (shape a).n).toList ∧
            Eventually (step1 Host.exe) (fun stop ↦ BuildStop k m stop ∨
              (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc chunk w,
                0 < chunk ∧
                ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
                TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
                let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
                freed = traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ∧
                PacketAt rt S σb tb tlsOff x pi a hold freed m cut.data T pool wp sc w stop.data ∧
                (prepared = true → ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
                LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
                Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
                Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
                  (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
                    σd.live = freed.foldl List.erase σb.live ∧
                    PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
                    (prepared = true → ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
                    witnessBlocks ret.data.dmem (proveBuildLoc.witness m) =
                      witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
                    layoutBlocks a.layout ret.data.dmem (frameAt m 1896) =
                      layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
                    gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem)) stop)) joined)) cut))
      ⟨m, Host.addrOf (k + 118)⟩

/-- P.10, deployed composition target supplying C5.01. Apply to the actual
P.08b admitted branch after P.06's `IsaTablesReady` has passed through
`ProgramPowersPreserved`; this discharges `ProgramPowersAt` even on the first
invocation with a cold pool. The model stack and owner-preserving return are
the result of the real build, not premises. Zero rows take the padding writer
on the inline route; 1025 rows include both a live tail and a whole padding
block. A genuine worker claim on a pooled return is a case receipt, not a
hypothesis imposed on every pooled schedule. The placed trace glue and P.04
`free` supply the drop. C5.01 still carries the packet through 3267. -/
def P10 [Host] : Prop := BuildReturn true

end ProverAsm.Wave0.Build

-- FILE EntryFz




namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

theorem left {rs rs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InRegions rs q) (hs : ∀ r ∈ rs, r ∈ rs') :
    InRegions rs' q := let ⟨r, hr, hq⟩ := h; ⟨r, hs r hr, hq⟩

theorem sub_list {α : Type} {x r : α} {rd tk tr ly hd sd : List α} (h : r ∈ x :: (rd ++ (tk ++ tr) ++ ly)) :
    r ∈ x :: (rd ++ tk ++ tr ++ ly ++ hd ++ sd) := by
  simp only [List.mem_cons, List.mem_append] at h ⊢
  tauto

theorem Entry.startAt [Host] {cold : Option Nat} {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (h8 : 8 ≤ S) (hl : BuildLink)
    (hp : ProgramPowersAt σ m.dmem) {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff)
    (hready : PoolAtStart cold σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hplaces : 2 ≤ T → PoolPlaces σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hplaced : PoolPlaced σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hs : ScratchPre T sc ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hb : BlocksOffPool σ pool wp T sc.tbs m.dmem ((rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    -- the clauses that the text does not have
    (n1 : RegionsApart (warmList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n4 : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q)
    (n5 : 2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
      RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m))
    (n8 : WideImage S σ tb tlsOff m) :
    WarmStartAt cold rt S σ tb tlsOff x.prog img steps a T pool wp sc m := by
  have hsub : ∀ r ∈ frameRegion S m :: callerRegions a m, r ∈ (rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) :=
    fun _ hr ↦ sub_list hr
  have hassoc : argRegions a m = buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) := by
    unfold argRegions
    rw [List.append_assoc]
  exact {
    rows := F.rows
    counters := ⟨F.bytecodeCountSize.trans F.rows.size, F.bytecodeCounts⟩
    layout := F.layout
    admitted := F.admitted
    args := F.args.atStart F.runtime.2.2.1 fun b hb ↦
      F.owned b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
    liveIn := F.liveIn
    eight := h8
    frame := F.frame
    stackOffLive := F.stackOffLive
    align := F.align
    df := F.df
    runtime := F.runtime
    link := n8.link
    buildLink := hl
    file := n8.file
    loader := n8.loader
    image := n8.image
    imageOffFrame := n8.imageOffFrame
    hole := F.hole
    tables := F.tables
    built := hp.2.2
    tablesOff := fun q hq hx ↦ by
      obtain ⟨r, hr, hx⟩ := hx
      unfold callerRegions argRegions at hr
      simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact n2 q hq ⟨r, List.mem_append_left _ hr, hx⟩
      · exact F.holdOff q (left hq F.tablesOwned) ⟨r, List.mem_append.mpr hr, hx⟩
      · exact n2 q hq ⟨r, List.mem_append_right _ hr, hx⟩
    owned := fun b hb ↦ F.owned b (List.mem_append_left _ hb)
    layoutOffTaken := n3
    regions := hassoc ▸ F.regions
    frameOff := hassoc ▸ F.frameOff
    readsOff := fun q hq ↦ n1 q hq
    tbs := htb
    offEq := hoff
    ready := hready
    places := hplaces
    placed := hplaced
    inTask := F.inTask
    scratchOff := fun q hq hx ↦ hs q hq (left hx hsub)
    offPool := fun b hbm ↦ hb b (hsub b hbm)
    tlsOffImage := n4
    thread := n5 }

#print axioms Entry.startAt
end ProverAsm.Wave0.Build

-- FILE WindowFz




namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Layout.X64.Build.Back (StateWindow WindowCore windowRegions windowBase stackBuf)

/-- **The frozen window** from the part of ours that names no pool, for a start `m'` with the registers of `m₀`. `hd`: the pool's state. -/
theorem window_of_core [Host] {rt rt₀ : Runtime} {S : Nat} {σ₀ σ' σ₁ σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {a : BuildArgs}
    {i : BitVec 64 → Prop} {m₀ m' m₁ m : MachineData} (W : WindowCore rt S σ' σ { a with inputs := i } m' m) {cold : Option Nat} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches}
    (h : BuildPreAt cold rt₀ S σ₁ T pool wp cell tb sc proveBuildLoc { a with inputs := i } m₁) (hr : rspOf m' = rspOf m₀)
    (hn : (stackBuf m, 8 * frameWord m 904) ∉ σ₀.live)
    (hd : DispatchAt rt S σ tb tlsOff (windowRegions a m) m) (hs : a.blocks.size = a.trace.keccak.size) :
    WindowAt rt S σ₀ σ tb tlsOff a m₀ m := by
  have hw : (shape a).slots * (shape a).n = ProverAsm.Layout.X64.Build.Back.windowWords a := by
    have hd : LeanVM.Protocol.Verifier.keccakDepth = 12 := by decide
    show 25 * (24 / LeanVM.Protocol.Verifier.keccakDepth) * 2 ^ _ = 50 * 2 ^ _
    rw [hd]
    rfl
  unfold WindowAt
  dsimp only
  rw [hw]
  exact ⟨h.shape, h.tableVars, h.bytecodeWindow, h.rowsFit, ⟨W.nine, Nat.succ_pos _, ⟨2, rfl⟩⟩, W.height.symm, hs,
    W.rowsLe, W.tasksLe, W.rsp.trans hr, W.runtime, W.frame, W.apart, hd, W.buf, W.cap, W.len,
    W.lenLe, W.lanes, W.lanesLive, W.stackLen, W.stackLive, hn, W.stackLe, W.words, W.depth, W.log, W.rbp,
    W.rbx, W.r15, W.noWrap, W.mapped, W.aligned, W.offLanes, W.column⟩

/-- The pool's part of the frozen window, with a pool. -/
theorem dispatch_of_state [Host] {rt : Runtime} {S : Nat} {σ₀ σ : RtState} {T : Nat} {pool wp tb : BitVec 64} {tlsOff : Nat}
    {sc : Scratches} {a : BuildArgs} {i : BitVec 64 → Prop} {m₀ m : MachineData}
    (W : StateWindow rt S σ₀ σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc { a with inputs := i } m₀ m)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64) : DispatchAt rt S σ tb tlsOff (windowRegions a m) m :=
  .inr ⟨T, pool, wp, sc, htb, hoff, hT, W.ready, W.places,
    ⟨W.placed.scratch, W.placed.starts, W.placed.tables, W.placed.buffers⟩, W.scratch, W.offPool⟩

theorem window_of_state [Host] {rt : Runtime} {S : Nat} {σ₀ σ : RtState} {T : Nat} {pool wp tb : BitVec 64}
    {tlsOff : Nat} {sc : Scratches} {a : BuildArgs} {m₀ m : MachineData}
    (W : StateWindow rt S σ₀ σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m₀) m₀ m)
    (h : BuildPreAt none rt S σ₀ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m₀) m₀)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64) (hs : a.blocks.size = a.trace.keccak.size) :
    WindowAt rt S σ₀ σ tb tlsOff a m₀ m :=
  window_of_core W.toWindowCore h rfl W.stackNew (dispatch_of_state W htb hoff hT) hs

#guard_axioms window_of_state
end ProverAsm.Wave0.Build

-- FILE LoneFz


namespace ProverAsm.Wave0.Build
open NativeRustcX64 ProverAsm.Runtime
/-- `Calls` gives the library at a claim's budget. -/
theorem Calls.loneLib [Host] {rt : Runtime} {S Sr Ss Sd Si : Nat} {tb : BitVec 64} {tlsOff : Nat}
    (C : Calls rt S Sr Ss Sd Si tb tlsOff) : LoneLib rt tb := by
  obtain ⟨rfl⟩ := C.libBudget
  exact ⟨⟨C.copy, C.moveBytes, C.set, C.cmp⟩, C.tlsPlt, C.tls, C.cxa, C.aligned, C.malloc, C.calloc, C.free, C.realloc⟩
#guard_axioms Calls.loneLib
end ProverAsm.Wave0.Build

-- FILE P10WarmFz







namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul

theorem fileAt_sub [Kraken.Labels] {d : DataMem} (h : FileAt proveImageAll d) : FileAt proveImage d where
  table t ht := h.table t (prove_sub_all.tables ht)
  part p hp := h.part p (prove_sub_all.parts hp)
  slot s hx := h.slot s (prove_sub_all.slots hx)
  jump j hj := h.jump j (prove_sub_all.jumps hj)

theorem loaderAt_sub [Kraken.Labels] {o : Nat} {m : MachineData} (h : LoaderAt proveImageAll o m) :
    LoaderAt proveImage o m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun l hl ↦ h1 l (prove_sub_all.got hl), fun l hl ↦ h2 l (prove_sub_all.weak hl), fun l hl ↦
      h3 l (prove_sub_all.tls hl), h4, h5⟩

theorem append_sub {α : Type} {a b c d : List α} (h : a ⊆ c) (h' : b ⊆ d) : a ++ b ⊆ c ++ d := fun x hx ↦ by
  rw [List.mem_append] at hx ⊢
  exact hx.imp (fun h1 ↦ h h1) fun h1 ↦ h' h1

theorem sizes_list {n ρ : Nat} {rows : Vector Nat 6} {m : MachineData} (h : ProveSizes n rows ρ m) :
    sizesOf m = ([n] ++ rows.toList ++ [ρ]).map (BitVec.ofNat 64) := by
  have h0 := h.rows 0 (by decide)
  have h1 := h.rows 1 (by decide)
  have h2 := h.rows 2 (by decide)
  have h3 := h.rows 3 (by decide)
  have h4 := h.rows 4 (by decide)
  have h5 := h.rows 5 (by decide)
  have hl : rows.toList = [rows[0], rows[1], rows[2], rows[3], rows[4], rows[5]] := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < 6 := by simpa using hi
    rw [Vector.getElem_toList]
    interval_cases i <;> rfl
  have e : sizesOf m = [frameWord m 2104, frameWord m 2056, frameWord m 2064, frameWord m 2072, frameWord m 2080,
      frameWord m 2088, frameWord m 2096, frameWord m 136].map (BitVec.ofNat 64) := by
    simp only [sizesOf, ProverAsm.Contract.Transcript.sizeSlots, List.map_cons, List.map_nil]
  simp only [Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  rw [e, hl, h0, h1, h2, h3, h4, h5, h.logMem, h.rate]
  simp only [List.cons_append, List.nil_append]

/-- The frozen packet from the facts of 2656 or of 2658. -/
theorem packet_of_end [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold bs : List (BitVec 64 × Nat)} {a : BuildArgs} {m m' cut : MachineData} {T : Nat} {pool wp : BitVec 64}
    {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64}
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (hp : ProgramPowersAt σ m.dmem)
    (E : EndAt rt S σ σ' T pool wp tb tlsOff sc a w Q (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)
      pi hold bs m m') (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64)
    (h1 : Q.1.toNat = frameWord cut 904) (h2 : Q.2 = stackBase cut) :
    PacketAt rt S σ' tb tlsOff x pi a hold bs m cut T pool wp sc w m' ∧ ProgramPowersAt σ' m'.dmem ∧
      TablesBuilt m'.dmem := by
  have H := E.state
  have hpow : ProgramPowersAt σ' m'.dmem := ⟨E.tables, hp.2.of_agree fun i hi ↦ E.tablesBytes _
    ⟨_, List.mem_cons_self, by
      have hi : i < 4 := hi
      show InRange (addrOf gPowTablesLabel) 56 (addrOf gPowTablesLabel + BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact ProverAsm.Runtime.inRange_add (by omega)⟩⟩
  refine ⟨?_, hpow, E.built⟩
  unfold PacketAt
  dsimp only
  rw [← h1, ← h2]
  have hsz := sizes_list E.sizes
  rw [F.rate.1] at hsz
  have hit := H.inTask
  rw [htb] at hit
  have htl : σ'.tls 0 = tb := E.main.trans F.dispatcher
  have hseed : SeedAt x (proveBuildLoc.program m) pi m' := ⟨E.seedSlot, E.seedIv, E.seedPi⟩
  have hlen : proveCommitLoc.msgLen m' = w.q.toList.length := H.sizes.len
  have hlogN : proveCommitLoc.logN m' = a.layout.shape.mu := E.mu
  have howned : ∀ b ∈ witnessBlocks m'.dmem (proveBuildLoc.witness m) ++
      layoutBlocks a.layout m'.dmem (frameAt m' 1896) ++ gPowBlocks m'.dmem ++ hold, b ∈ σ'.live := by
    intro b hb
    rw [List.mem_append] at hb
    rcases hb with hb | hb
    · exact E.owned b hb
    · exact (E.held b hb).2.2.1
  have ew : proveBuildLoc.witness m' = proveBuildLoc.witness m := by
    unfold proveBuildLoc frameAt
    dsimp only
    rw [E.rsp]
  rw [← ew] at howned
  have hks := H.ks
  have hblk := H.block
  rw [E.msg] at hks hblk
  exact ⟨E.rsp, H.df, H.rt, htl, htb, hoff, hT, H.ready, E.places,
    ⟨E.placed.scratch, E.placed.starts, E.placed.tables, E.placed.buffers⟩, H.frame, hit, fileAt_sub E.file,
        loaderAt_sub E.loader,
    fun r hr ↦ E.image r (append_sub prove_sub_all.all (prove_sub_all.cells tb) hr), H.hole, E.tables, fun _ ↦
        ⟨hpow, E.built, E.tablesSame, E.tablesBytes⟩, E.tablesApart,
    howned,
    fun q ⟨b, hb, hq⟩ ↦ (E.held b hb).2.2.2 q hq, E.msg, E.msgNe, hblk, E.msgCap, E.msgStack, E.msgFrame, E.msgOff,
    hlen, E.msgLen, hks, E.layoutAt, hlogN, E.lanes, H.live, E.regs, E.slots,
    hsz, hseed, E.lateIn⟩

/-- **The frozen clauses at 2656 and at 2658**, from the end of the build for a start with a pool or with none. -/
theorem stop_of_end [Host] {rt rt₀ : Runtime} {S Sr k drop : Nat} {σ σb : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {cold : Option Nat} {T₀ T : Nat} {pool₀ wp₀ pool wp : BitVec 64}
    {sc₀ sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {cut : MachineData} {stop : MachineState}
    (hk : Placed Prove.CpuProveExecution.code k) (hdropc : Placed Execute.TraceTraceTrace.code drop) (hSr : Sr + 56 ≤ S)
    (hdf : DfKept) (hfree : FreeSpec rt Sr)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (hpow : ProgramPowersAt σ m.dmem)
    (W : WarmStartAt cold rt₀ S σ tb tlsOff x.prog img steps a T₀ pool₀ wp₀ sc₀ m) (hpc : stop.pc = Host.addrOf (k + 2656))
    (E : EndAt rt S σ σb T pool wp tb tlsOff sc a w (ProverAsm.Layout.X64.Build.stackQ cut) (fiatShamirIv (bytecodeWords x.prog))
      (publicInputDigest x.input) pi hold (traceBlocks stop.data.dmem (frameAt stop.data 536)) m stop.data)
    (t : TraceEnd S σb T pool wp (tb + addrOf workerIdDtpoffLabel) sc a w.q.toList (traceBlocks stop.data.dmem (frameAt stop.data 536)) m
      stop.data)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64) (hle : 8 * frameWord cut 904 ≤ 2 ^ 63 - 8) :
    ∃ σb T pool wp sc chunk w,
                0 < chunk ∧
                ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
                TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
                let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
                freed = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ∧
                PacketAt rt S σb tb tlsOff x pi a hold freed m cut T pool wp sc w stop.data ∧
                (ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
                LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
                Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
                Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
                  (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
                    σd.live = freed.foldl List.erase σb.live ∧
                    PacketAt rt S σd tb tlsOff x pi a hold [] m cut T pool wp sc w ret.data ∧
                    (ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
                    witnessBlocks ret.data.dmem (proveBuildLoc.witness m) =
                      witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
                    layoutBlocks a.layout ret.data.dmem (frameAt m 1896) =
                      layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
                    gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem)) stop := by
  have hdrop := ProverX64V3Clmul.Shim.Drop.Trace.dropTrace_nostop (S := Sr + 48) hdropc hdf hfree (Nat.le_refl _)
  obtain ⟨chunk, h0, hbuild⟩ := E.build
  have hfr : ∀ k, frameAt m k = frameAt stop.data k := fun k ↦ by
    unfold frameAt
    rw [E.rsp]
  have e536 : proveBuildLoc.trace m = frameAt stop.data 536 := hfr 536
  have h904 : (ProverAsm.Layout.X64.Build.stackQ cut).1.toNat = frameWord cut 904 := by
    show (BitVec.ofNat 64 (frameWord cut 904)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨P1, P2⟩ := packet_of_end (cut := cut) F hpow E htb hoff hT h904 rfl
  refine ⟨σb, T, pool, wp, sc, chunk, w, h0, hbuild, ?_⟩
  dsimp only
  rw [e536]
  refine ⟨t.at_, t.same.symm, P1, P2, t.lend, t.regions, ?_⟩
  have hret := E.toReturn t W hk hdrop (by omega)
  obtain ⟨st, pc⟩ := stop
  obtain rfl : pc = _ := hpc
  refine hret.mono fun ret ⟨hpc, σd, hlv, hE2, b1, b2, b3⟩ ↦ .inr ⟨hpc, σd, hlv, ?_⟩
  obtain ⟨P3, P4⟩ := packet_of_end (cut := cut) F hpow hE2 htb hoff hT h904 rfl
  have e2 : frameAt m 1896 = frameAt ret.data 1896 := by
    unfold frameAt
    rw [hE2.rsp]
  refine ⟨P3, P4, b1, ?_, b3⟩
  rw [← e2, ← hfr] at b2
  exact b2

/-- The frozen P.10 where the pool is set up at 118. -/
theorem p10_warm [Host] {rt : Runtime} {S Sr Ss Sd Si S2 Sm k drop : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (hk : Placed Prove.CpuProveExecution.code k) (hcodes : CodePlaced (windowCode ++ finishCode))
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (C : Calls rt S Sr Ss Sd Si tb tlsOff)
    (K : FinishStacks rt S Sr Sd Si S2 Sm) (hcpyM : MemcpySpec Sm) (hpow : ProgramPowersAt σ m.dmem)
    (hdropc : Placed Execute.TraceTraceTrace.code drop) (hSr : Sr + 56 ≤ S)
    {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64)
    (hready : PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hplaces : 2 ≤ T → PoolPlaces σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hplaced : PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hs : ScratchPre T sc ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
      hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hb : BlocksOffPool σ pool wp T sc.tbs m.dmem ((rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    -- the premises that the text does not have
    (hsort : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced) (hl : BuildLink)
    (n1 : RegionsApart (warmList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n4 : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q)
    (n5 : 2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
      RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m))
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (n7 : rt.budget + 51608 ≤ Sd ∧ 51888 ≤ Sd) (n8 : WideImage S σ tb tlsOff m) :
    Eventually (step1 Host.exe) (fun cut ↦ BuildStop k m cut ∨
      (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
        Eventually (step1 Host.exe) (fun joined ↦ BuildStop k m joined ∨
          (joined.pc = Host.addrOf (k + 2009) ∧
            ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data)
              (keccakInputsOf a.blocks (shape a).n).toList ∧
            Eventually (step1 Host.exe) (fun stop ↦ BuildStop k m stop ∨
              (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc chunk w,
                0 < chunk ∧
                ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
                TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
                let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
                freed = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ∧
                PacketAt rt S σb tb tlsOff x pi a hold freed m cut.data T pool wp sc w stop.data ∧
                (ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
                LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
                Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
                Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
                  (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
                    σd.live = freed.foldl List.erase σb.live ∧
                    PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
                    (ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
                    witnessBlocks ret.data.dmem (proveBuildLoc.witness m) =
                      witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
                    layoutBlocks a.layout ret.data.dmem (frameAt m 1896) =
                      layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
                    gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem)) stop)) joined)) cut))
      ⟨m, Host.addrOf (k + 118)⟩ := by
  have W : WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m := F.startAt (cold := none) (by have := C.sortStack; omega) hl hpow htb hoff hready hplaces
    ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 n4 n5 n8
  have mem1 : ∀ c ∈ windowCode, ∃ k, Placed c k := fun c hc ↦ hcodes c (List.mem_append_left _ hc)
  have mem2 : ∀ c ∈ finishCode, ∃ k, Placed c k := fun c hc ↦ hcodes c (List.mem_append_right _ hc)
  obtain ⟨kt, hkt⟩ := mem1 Pool.Closure0Closure0.code (by simp [windowCode])
  obtain ⟨kj, hkj⟩ := mem1 Witness.SplitStackClosure3Closure0.code (by simp [windowCode])
  obtain ⟨ka, hka⟩ := mem1 Isa.RustcRustAlloc.code (by simp [windowCode])
  obtain ⟨kr, hkr⟩ := mem1 Runtime.ReserveCore.code (by simp [windowCode])
  obtain ⟨kf, hkf⟩ := mem1 Runtime.FinishGrowCore.code (by simp [windowCode])
  obtain ⟨kb, hkb⟩ := mem1 KeccakGkr.WitnessBlockLanesInto.code (by simp [windowCode])
  obtain ⟨kl, hkl⟩ := mem1 KeccakGkr.Closure0Closure1.code (by simp [windowCode])
  obtain ⟨kn, hkn⟩ := mem1 Keccak.WitnessXor.code (by simp [windowCode])
  obtain ⟨kR, hkR⟩ := mem2 KeccakGkr.RunClosure1Closure0.code (by simp [finishCode])
  obtain ⟨kL, hkL⟩ := mem2 KeccakGkr.Closure1Closure1.code (by simp [finishCode])
  obtain ⟨kc, hkc⟩ := mem2 Witness.Closure5Closure3Closure0.code (by simp [finishCode])
  obtain ⟨km, hkm⟩ := mem2 Witness.Closure5Closure2.code (by simp [finishCode])
  -- the parts of the entry that the end needs
  have hsub : ∀ {rs : List (BitVec 64 × Nat)},
      (∀ r ∈ rs, r ∈ hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) →
      ∀ r ∈ rs, r ∈ (rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
        hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) := fun h r hr ↦ by
    have := h r hr
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have hsS := hsub (rs := seedRegions pi m) fun r hr ↦ List.mem_append_right _ hr
  have hsH := hsub (rs := hold) fun r hr ↦ List.mem_append_left _ hr
  have hseed : SeedIn S σ T pool wp tb sc (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := {
    slot := F.seed.1
    iv := F.seed.2.1
    pi := F.seed.2.2
    noWrap := fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact F.seedBounds.1
      · obtain rfl := List.mem_singleton.mp hr
        exact F.seedBounds.2
    off := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := F.seedOff q hq
      refine ⟨⟨h1, h5⟩, fun hx ↦ (W.frame_split hx).elim h2 fun hx ↦
        h3 (ProverAsm.Layout.X64.Build.Back.rsp_frag hx), fun hx ↦ h4 ⟨_, List.mem_append_right _
          (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩), hx⟩⟩
    scratch := fun q hq hx ↦ hs q hq (left hx hsS)
    offPool := fun b hbm ↦ hb b (hsS b hbm) }
  have hkeep : Keeps σ T pool wp sc a hold m := ⟨fun b hbm ↦ F.owned b (List.mem_append_right _ hbm), F.holdOff,
    fun q hq hx ↦ hs q hq (left hx hsH), fun b hbm ↦ hb b (hsH b hbm)⟩
  have hfc : ProverAsm.Layout.X64.Build.S4.FillsCode := by
    constructor <;> first
      | exact mem2 _ (by simp [finishCode])
      | exact ⟨mem2 _ (by simp [finishCode]), mem2 _ (by simp [finishCode]), mem2 _ (by simp [finishCode]), mem2 _ (by
          simp [finishCode]),
          mem2 _ (by simp [finishCode])⟩
  refine (W.build (S2 := S2) (Sm := Sm) F.args.lanesHeld F.spanBound hk hkt hkj hka ⟨hkr, hkf, hsort, hkb, hkl, hkn⟩ hkR hkL hkc hkm hfc
    C.paddingStack C.malloc C.calloc C.realloc C.aligned C.free C.set C.tls C.tlsPlt C.drain K.workerBudget K.claim
    K.memoryCopy K.linear (htb.symm ▸ C.loneLib) C.copy hcpyM (C.libBudget ▸ ⟨C.copy, C.moveBytes, C.set, C.cmp⟩) n7.1
        n7.2 K.fillDrain
    K.fillLib).mono fun cut hx ↦ ?_
  rcases hx with hx | ⟨hpc, ⟨σw, hw⟩, hx⟩
  · exact .inl (.inl hx.failure)
  refine .inr ⟨hpc, σw, window_of_state hw W.buildPre htb hoff hT F.rows.agrees.blocksSize, hx.mono fun joined hx ↦ ?_⟩
  refine hx.imp (fun hx ↦ .inl hx.failure) fun ⟨hpc, hks, hx⟩ ↦ ⟨hpc, hks, hx.bind fun mid hx ↦ ?_⟩
  rcases hx with hx | ⟨-, -, hx⟩
  · exact .done _ (.inl (.inl hx.failure))
  refine hx.mono fun stop ⟨hpc, hE, hQ⟩ ↦ .inr ⟨hpc, ?_⟩
  obtain ⟨σb, lines, w, E, t⟩ := W.endAt_of_post hE hQ hseed (F.rate.1 ▸ F.rate.2) hkeep n6
  exact stop_of_end hk hdropc hSr C.df C.free F hpow W hpc E t htb hoff hT hw.stackLe

#guard_axioms stop_of_end
#guard_axioms packet_of_end
#guard_axioms p10_warm
end ProverAsm.Wave0.Build

-- FILE P10OneFz




namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul

/-- **The start with no pool**, from the frozen entry. -/
theorem Entry.coldStart [Host] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (h8 : 8 ≤ S) (hpow : ProgramPowersAt σ m.dmem) (hl : BuildLink)
    {T : Nat} {line : BitVec 64 × Nat} (ht : TopologyAt T m.dmem) (hc : ColdAt proveImage rt σ tb tlsOff line m)
    (ho : RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line]
      ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (n1 : RegionsApart (warmList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken) (n8 : WideImage S σ tb tlsOff m) :
    WarmStartAt (some T) rt S σ tb tlsOff x.prog img steps a 1 0#64 0#64 (coldScratch tb tlsOff line) m := by
  have hlive : ∀ b ∈ gPowBlocks m.dmem, b ∈ σ.live := fun b hb ↦ F.owned b (List.mem_append_right _ (F.tablesOwned b hb))
  have hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m.dmem) q := fun q hq ⟨r, hr, hx⟩ ↦
    ho q ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩ ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ (F.tablesOwned r hr))), hx⟩
  exact F.startAt (cold := some T) (T := 1) (pool := 0#64) (wp := 0#64) (sc := coldScratch tb tlsOff line) h8 hl hpow
    rfl rfl (hc.noPool F.link ht) (fun h ↦ absurd h (by decide)) (hc.placed F.link hlive hline) (scratchPre_cold ho) blocksOffPool_one n1 n2 n3
    (hc.tls_fixed n8.link) (fun h ↦ absurd h (by decide)) n8

/-- **The frozen P.10 with no pool and one thread**: the start is one with a pool of one thread. -/
theorem p10_one [Host] {rt : Runtime} {S Sr Ss Sd Si S2 Sm k drop : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (hk : Placed Prove.CpuProveExecution.code k) (hcodes : CodePlaced (windowCode ++ finishCode))
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (C : Calls rt S Sr Ss Sd Si tb tlsOff)
    (K : FinishStacks rt S Sr Sd Si S2 Sm) (hcpyM : MemcpySpec Sm) (hpow : ProgramPowersAt σ m.dmem)
    (hdropc : Placed Execute.TraceTraceTrace.code drop) (hSr : Sr + 56 ≤ S)
    {line : BitVec 64 × Nat} (ht : TopologyAt 1 m.dmem) (hc : ColdAt proveImage rt σ tb tlsOff line m)
    (ho : RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line]
      ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hsort : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced) (hl : BuildLink)
    (n1 : RegionsApart (warmList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (n7 : rt.budget + 51608 ≤ Sd ∧ 51888 ≤ Sd) (n8 : WideImage S σ tb tlsOff m) :
    Eventually (step1 Host.exe) (fun cut ↦ BuildStop k m cut ∨
      (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
        Eventually (step1 Host.exe) (fun joined ↦ BuildStop k m joined ∨
          (joined.pc = Host.addrOf (k + 2009) ∧
            ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data)
              (keccakInputsOf a.blocks (shape a).n).toList ∧
            Eventually (step1 Host.exe) (fun stop ↦ BuildStop k m stop ∨
              (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc chunk w,
                0 < chunk ∧
                ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
                TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
                let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
                freed = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ∧
                PacketAt rt S σb tb tlsOff x pi a hold freed m cut.data T pool wp sc w stop.data ∧
                (ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
                LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
                Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
                Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
                  (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
                    σd.live = freed.foldl List.erase σb.live ∧
                    PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
                    (ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
                    witnessBlocks ret.data.dmem (proveBuildLoc.witness m) =
                      witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
                    layoutBlocks a.layout ret.data.dmem (frameAt m 1896) =
                      layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
                    gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem)) stop)) joined)) cut))
      ⟨m, Host.addrOf (k + 118)⟩ := by
  have W := (F.coldStart (by have := C.sortStack; omega) hpow hl ht hc ho n1 n2 n3 n8).one F.link
  exact p10_warm hk hcodes F C K hcpyM hpow hdropc hSr rfl rfl (by decide) W.ready W.places
    ⟨W.placed.scratch, W.placed.starts, W.placed.tables, W.placed.buffers⟩ (scratchPre_cold ho) blocksOffPool_one hsort hl n1 n2 n3
    W.tlsOffImage W.thread n6 n7 n8

#guard_axioms p10_one
end ProverAsm.Wave0.Build

-- FILE P10TwoFz







namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul
open ProverAsm.Layout.X64.Build (BuildCode Callees1856)

/-- **The frozen P.10 with no pool and two threads or more.** -/
theorem p10_two [Host] {rt : Runtime} {S Sr Ss Sd Si S2 Sm k drop : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (hk : Placed Prove.CpuProveExecution.code k) (hcodes : CodePlaced (windowCode ++ finishCode))
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (C : Calls rt S Sr Ss Sd Si tb tlsOff)
    (K : FinishStacks rt S Sr Sd Si S2 Sm) (hcpyM : MemcpySpec Sm) (hpow : ProgramPowersAt σ m.dmem)
    (hdropc : Placed Execute.TraceTraceTrace.code drop) (hSr : Sr + 56 ≤ S)
    {T : Nat} {line : BitVec 64 × Nat} (h2 : 2 ≤ T) (hT : T < 2 ^ 64) (ht : TopologyAt T m.dmem)
    (hc : ColdAt proveImage rt σ tb tlsOff line m)
    (ho : RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line]
      ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    -- the premises that the text does not have
    (hsort : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced) (hl : BuildLink)
    (n1 : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (n7 : rt.budget + 51608 ≤ Sd ∧ 51888 ≤ Sd) (n8 : WideImage S σ tb tlsOff m) :
    Eventually (step1 Host.exe) (fun cut ↦ BuildStop k m cut ∨
      (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
        Eventually (step1 Host.exe) (fun joined ↦ BuildStop k m joined ∨
          (joined.pc = Host.addrOf (k + 2009) ∧
            ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data)
              (keccakInputsOf a.blocks (shape a).n).toList ∧
            Eventually (step1 Host.exe) (fun stop ↦ BuildStop k m stop ∨
              (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc chunk w,
                0 < chunk ∧
                ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
                TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
                let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
                freed = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ∧
                PacketAt rt S σb tb tlsOff x pi a hold freed m cut.data T pool wp sc w stop.data ∧
                (ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
                LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
                Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
                Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
                  (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
                    σd.live = freed.foldl List.erase σb.live ∧
                    PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
                    (ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
                    witnessBlocks ret.data.dmem (proveBuildLoc.witness m) =
                      witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
                    layoutBlocks a.layout ret.data.dmem (frameAt m 1896) =
                      layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
                    gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem)) stop)) joined)) cut))
      ⟨m, Host.addrOf (k + 118)⟩ := by
  have W := F.coldStart (by have := C.sortStack; omega) hpow hl ht hc ho (fun q hq ↦ n1 q (warmList_image hq)) n2 n3 n8
  have mem1 : ∀ c ∈ windowCode, ∃ k, Placed c k := fun c hc ↦ hcodes c (List.mem_append_left _ hc)
  have mem2 : ∀ c ∈ finishCode, ∃ k, Placed c k := fun c hc ↦ hcodes c (List.mem_append_right _ hc)
  obtain ⟨kt, hkt⟩ := mem1 Pool.Closure0Closure0.code (by simp [windowCode])
  obtain ⟨kj, hkj⟩ := mem1 Witness.SplitStackClosure3Closure0.code (by simp [windowCode])
  obtain ⟨ka, hka⟩ := mem1 Isa.RustcRustAlloc.code (by simp [windowCode])
  obtain ⟨kr, hkr⟩ := mem1 Runtime.ReserveCore.code (by simp [windowCode])
  obtain ⟨kf, hkf⟩ := mem1 Runtime.FinishGrowCore.code (by simp [windowCode])
  obtain ⟨kb, hkb⟩ := mem1 KeccakGkr.WitnessBlockLanesInto.code (by simp [windowCode])
  obtain ⟨kl, hkl⟩ := mem1 KeccakGkr.Closure0Closure1.code (by simp [windowCode])
  obtain ⟨kn, hkn⟩ := mem1 Keccak.WitnessXor.code (by simp [windowCode])
  obtain ⟨kR, hkR⟩ := mem2 KeccakGkr.RunClosure1Closure0.code (by simp [finishCode])
  obtain ⟨kL, hkL⟩ := mem2 KeccakGkr.Closure1Closure1.code (by simp [finishCode])
  obtain ⟨kc, hkc⟩ := mem2 Witness.Closure5Closure3Closure0.code (by simp [finishCode])
  obtain ⟨km, hkm⟩ := mem2 Witness.Closure5Closure2.code (by simp [finishCode])
  have hfc : ProverAsm.Layout.X64.Build.S4.FillsCode := by
    constructor <;> first
      | exact mem2 _ (by simp [finishCode])
      | exact ⟨mem2 _ (by simp [finishCode]), mem2 _ (by simp [finishCode]), mem2 _ (by simp [finishCode]), mem2 _ (by simp [finishCode]),
          mem2 _ (by simp [finishCode])⟩
  have s1 := C.setupStack
  have s2 := K.fillInit
  have s3 := K.fillDrain
  have L : ColdLibs rt S Sr Sd S2 Sm (max Si 8) tb tlsOff := {
    malloc := C.malloc
    calloc := C.calloc
    realloc := C.realloc
    aligned := C.aligned
    free := C.free
    memset := C.set
    memcpy := C.copy
    memcpyM := hcpyM
    mem := C.libBudget ▸ ⟨C.copy, C.moveBytes, C.set, C.cmp⟩
    tls := C.tls
    plt := C.tlsPlt
    drain := C.drain
    lone := C.loneLib
    df := C.df
    pool := C.pool.up (Nat.le_max_left _ _)
    si8 := Nat.le_max_right _ _
    si := by omega
    pad := C.paddingStack
    copyM := K.memoryCopy
    budget := K.workerBudget
    claim := K.claim
    linear := K.linear
    fillB := n7.1
    fillS := n7.2
    fillD := K.fillDrain
    fillL := K.fillLib
    fillI := by omega }
  have hcb : BuildCode k kt kj kR kL kn kc km := ⟨hk, hkt, hkj, hkR, hkL, hkn, hkc, hkm⟩
  have hcs : Callees1856 kr kf kb kl kn := ⟨hkr, hkf, hsort, hkb, hkl, hkn⟩
  have E := coldCx_env W F.args.lanesHeld F.spanBound F.link n1 F.imageOffFrame hc hT L hcb hfc hcs
  -- a stop of the run is a frozen one
  have hstop : ∀ {e}, ColdEndStop (ProverX64V3Clmul.Runtime.holeRt rt m.dmem) (max Si 8) tb tlsOff ⟨m, Host.addrOf (k + 118)⟩ e →
      BuildStop k m e := fun {e} he ↦ by
    rcases he with he | he
    · exact .inl he.failure
    · obtain ⟨h1, s, r1, r2⟩ := PoolStopIn.run he
      exact .inr ⟨hc.once, ⟨T, h2, ht⟩, h1, s, r1, r2⟩
  -- the parts of the entry that the end needs, with the hole owned
  have hsub : ∀ {rs : List (BitVec 64 × Nat)},
      (∀ r ∈ rs, r ∈ hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) →
      ∀ r ∈ rs, r ∈ (rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
        hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) := fun h r hr ↦ by
    have := h r hr
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have hsS := hsub (rs := seedRegions pi m) fun r hr ↦ List.mem_append_right _ hr
  have hsH := hsub (rs := hold) fun r hr ↦ List.mem_append_left _ hr
  have hs := scratchPre_cold ho
  have hseed0 : SeedIn S σ 1 0#64 0#64 tb (coldScratch tb tlsOff line)
      (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := {
    slot := F.seed.1
    iv := F.seed.2.1
    pi := F.seed.2.2
    noWrap := fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact F.seedBounds.1
      · obtain rfl := List.mem_singleton.mp hr
        exact F.seedBounds.2
    off := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := F.seedOff q hq
      refine ⟨⟨h1, h5⟩, fun hx ↦ (W.frame_split hx).elim h2 fun hx ↦
        h3 (ProverAsm.Layout.X64.Build.Back.rsp_frag hx), fun hx ↦ h4 ⟨_, List.mem_append_right _
          (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩), hx⟩⟩
    scratch := fun q hq hx ↦ hs q hq (left hx hsS)
    offPool := blocksOffPool_one }
  have hseed : SeedIn S (ProverX64V3Clmul.Runtime.withHole σ m.dmem) 1 0#64 0#64 tb (coldScratch tb tlsOff line)
      (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := { hseed0 with
    off := fun q hq ↦ by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hseed0.off q hq
      refine ⟨⟨fun ho ↦ ho.elim h1 fun hf ↦ ?_, h2⟩, h3⟩
      have h6 := hseed0.isSome hq
      have h7 := hf.2
      rw [Option.isNone_iff_eq_none] at h7
      rw [h7] at h6
      cases h6
    offPool := blocksOffPool_one }
  have hkeep : Keeps (ProverX64V3Clmul.Runtime.withHole σ m.dmem) 1 0#64 0#64 (coldScratch tb tlsOff line) a hold m :=
    ⟨fun b hbm ↦ F.owned b (List.mem_append_right _ hbm), F.holdOff, fun q hq hx ↦ hs q hq (left hx hsH), blocksOffPool_one⟩
  refine (coldCx_run W F.args.lanesHeld F.spanBound F.link n1 F.imageOffFrame hc hT F.dispatcher L hcb hka hfc hcs).mono
    fun cut hx ↦ ?_
  rcases hx with hx | ⟨hpc, hw, hx⟩
  · exact .inl (hstop hx)
  have hw' : ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧ 8 * frameWord cut.data 904 ≤ 2 ^ 63 - 8 := by
    rcases Cx.Window.back (rt := rt) (σ0 := σ) rfl rfl hw with ⟨σw, w⟩ | ⟨σw, rt₀, σ1, p, wp, sc, i, m1, w, hB, hr, htb, hoff, hn⟩
    · exact ⟨σw, window_of_core w.toWindowCore W.buildPre rfl w.stackNew
        (.inl ⟨T, line, hT, w.topology, w.cold, fun q hq hx ↦ w.scratch q hq hx⟩) F.rows.agrees.blocksSize, w.stackLe⟩
    · exact ⟨σw, window_of_core w.toWindowCore hB hr hn (dispatch_of_state w htb hoff hT) F.rows.agrees.blocksSize, w.stackLe⟩
  obtain ⟨σw, hw', hle⟩ := hw'
  refine .inr ⟨hpc, σw, hw', hx.mono fun joined hx ↦ ?_⟩
  refine hx.imp (fun hx ↦ hstop hx) fun ⟨hpc, hks, hx⟩ ↦ ⟨hpc, hks, hx.bind fun mid hx ↦ ?_⟩
  rcases hx with hx | ⟨-, -, hx⟩
  · exact .done _ (.inl (hstop hx))
  refine hx.mono fun stop ⟨hpc, hE⟩ ↦ .inr ⟨hpc, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hQ⟩ := id hE
  obtain ⟨σb, T', pool, wp, sc, w, hEnd, t, htb, hoff, rfl, -⟩ := Cx.Ended.back (rt := rt) (σ := σ)
    (c := { coldCx rt S (max Si 8) tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m with
      Stp := ColdEndStop (ProverX64V3Clmul.Runtime.holeRt rt m.dmem) (max Si 8) tb tlsOff ⟨m, Host.addrOf (k + 118)⟩ }) rfl rfl E.start n1 F.dispatcher
    hseed (fun q hq ↦ (F.seedOff q hq).2.2.2.1) (F.rate.1 ▸ F.rate.2) hkeep n6 hQ hE
  exact stop_of_end hk hdropc hSr C.df C.free F hpow W hpc hEnd t htb hoff hT hle

#guard_axioms p10_two
end ProverAsm.Wave0.Build

-- FILE RestFz





namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverX64V3Clmul

/-- The five functions of the sort are in the frozen list of the code. -/
theorem sortPlaced [Host] (h : CodePlaced windowCode) : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced := by
  constructor <;> exact h _ (by simp [windowCode])

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
  (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (R : BuildRest S σ tb tlsOff a m)
include F

/-- What the build reads is in the caller's three objects or in the program's block, which is live. -/
theorem Entry.reads_cases {q : BitVec 64} (h : InRegions (buildReads proveBuildLoc m) q) : InRegions (callerObjs m) q ∨
    InRange (vecBlock m.dmem (proveBuildLoc.program m) 48).1 (vecBlock m.dmem (proveBuildLoc.program m) 48).2 q := by
  obtain ⟨r, hr, hq⟩ := h
  simp only [buildReads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inl ⟨_, List.mem_cons_self, hq⟩
  · exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  · obtain ⟨p, ⟨cap, h0, -, h2, hle, -⟩, -⟩ := F.args.2.1
    refine .inr (Nat.lt_of_lt_of_le hq ?_)
    show 48 * _ ≤ 48 * _
    rw [wordOf_usizeAt h0, wordOf_usizeAt h2]
    omega

theorem Entry.program_live : vecBlock m.dmem (proveBuildLoc.program m) 48 ∈ σ.live :=
  F.owned _ (List.mem_append_right _ F.programOwned)

theorem Entry.tables_live {b : BitVec 64 × Nat} (h : b ∈ gPowBlocks m.dmem) : b ∈ σ.live :=
  F.owned _ (List.mem_append_right _ (F.tablesOwned b h))

include R

/-- What a run with a pool uses of the image is off what the build reads. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest.warm_reads :
    RegionsApart (warmList tb) (buildReads proveBuildLoc m) := fun q hq hx ↦ by
  rcases F.reads_cases hx with hx | hx
  · exact (R.objs q hx).1 hq
  · obtain ⟨r, hr, hq⟩ := warmList_image hq
    exact ((R.image.image r hr).2 q hq).2 _ F.program_live hx

/-- The image is off what the build reads, if this run sets the pool up. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest.image_reads (hu : PoolUninit m.dmem) {T : Nat} (ht : TopologyAt T m.dmem) (hT : 2 ≤ T) :
    RegionsApart (imageList tb) (buildReads proveBuildLoc m) := fun q hq hx ↦ by
  rcases F.reads_cases hx with hx | hx
  · exact R.setup hu T ht hT q hq hx
  · obtain ⟨r, hr, hq⟩ := hq
    exact ((R.image.image r hr).2 q hq).2 _ F.program_live hx

/-- `TABLES`' buffers are off what the build reads and off the layout. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest.tables_reads : RegionsApart (gPowBlocks m.dmem)
    (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) := fun q ⟨b, hb, hq⟩ hx ↦ by
  have hl := F.tables_live hb
  obtain ⟨h1, h2⟩ := R.tables b hb
  obtain ⟨r, hr, hx⟩ := hx
  rcases List.mem_append.mp hr with hr | hr
  · rcases F.reads_cases ⟨r, hr, hx⟩ with hx | hx
    · exact (R.objs q hx).2 ⟨b, hb, hq⟩
    · exact h1 (live_eq F.runtime.2.2.1 hl F.program_live hq hx)
  · exact h2 (live_eq F.runtime.2.2.1 hl (F.owned r (List.mem_append_left _ (List.mem_append_right _ hr))) hq hx ▸ hr)

/-- **The layout's blocks are off what the build frees.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest.layout_taken : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken :=
  fun _ ⟨b, hb, hq⟩ ⟨r, hr, hx⟩ ↦ R.layout b hb (List.mem_append_left _ (live_eq F.runtime.2.2.1
    (F.owned b (List.mem_append_left _ (List.mem_append_right _ hb)))
    (F.owned r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))) hq hx ▸ hr))

/-- The threads' part of a pool that is there. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest.pool {T : Nat} {pool wp : BitVec 64} {sc : Scratches} (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff)
    (hready : PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hb : ∀ q, InRange (vecBlock m.dmem (proveBuildLoc.program m) 48).1
      (vecBlock m.dmem (proveBuildLoc.program m) 48).2 q → ¬ PoolLate σ pool wp T sc.tbs m.dmem q) :
    (∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q) ∧
      (2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
        RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m)) := by
  refine ⟨fun i hi q hq ↦ ?_, fun hT ho q hq hx ↦ ?_⟩
  · by_cases h0 : 0 < i
    · exact R.threads T pool wp sc htb hoff hready i h0 hi q hq
    · obtain rfl : i = 0 := by omega
      rintro ⟨r, hr, hin⟩
      rcases hq with hq | hq | ⟨h0, -⟩
      · rw [htb, hoff, scratchCell_obj R.image.loader.scratch] at hq
        exact obj_fixed R.image.link (setupObj_in setup_sub_proveAll scratch_obj) hr hin hq
      · rw [htb] at hq
        exact obj_fixed R.image.link (setupObj_in setup_sub_proveAll worker_obj) hr hin hq
      · omega
  · obtain ⟨r, hr, hq⟩ := hq
    obtain rfl := List.mem_singleton.mp hr
    have hlive := ((hready.1.2.2.2.2.2.2.1 hT).2.2.1 0 (by omega) ho).1
    rcases F.reads_cases hx with hx | hx
    · exact R.record T pool wp sc htb hoff hready hT ho q ⟨_, List.mem_singleton_self _, hq⟩ hx
    · have e := live_eq F.runtime.2.2.1 hlive F.program_live hq hx
      rw [← e] at hb
      have hp : InRange (threadOf m.dmem wp 0) threadBytes
          (threadOf m.dmem wp 0 + BitVec.ofNat 64 threadParker + BitVec.ofNat 64 0) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_offset (by decide)
      exact hb _ hp (.inl ⟨hT, .inr (.inr ⟨0, by omega, ho, inRange_offset (by decide)⟩)⟩)

end

#guard_axioms ProverAsm.Contract.Prove.EntryImage.BuildRest.pool
#guard_axioms ProverAsm.Contract.Prove.EntryImage.BuildRest.tables_reads
#guard_axioms ProverAsm.Contract.Prove.EntryImage.BuildRest.layout_taken
end ProverAsm.Wave0.Build

-- FILE P10Fz







namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul

/-- **The frozen P.10**, for every case of the entry's dispatch: from 118 to the cuts at 1856, 2009, 2656 and 2658, each with the
frozen clauses, or to a frozen stop. -/
theorem p10 [Host] {rt : Runtime} {S Sr Ss Sd Si S2 Sm k drop : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (hk : Placed Prove.CpuProveExecution.code k) (hcodes : CodePlaced (windowCode ++ finishCode))
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (C : Calls rt S Sr Ss Sd Si tb tlsOff)
    (K : FinishStacks rt S Sr Sd Si S2 Sm) (hcpyM : MemcpySpec Sm) (hpow : ProgramPowersAt σ m.dmem)
    (hdropc : Placed Execute.TraceTraceTrace.code drop) (hSr : Sr + 56 ≤ S)
    -- what the text does not say
    (R : BuildRest S σ tb tlsOff a m) (hclaim : rt.budget + 51608 ≤ Sd ∧ 51888 ≤ Sd) :
    Eventually (step1 Host.exe) (fun cut ↦ BuildStop k m cut ∨
      (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
        Eventually (step1 Host.exe) (fun joined ↦ BuildStop k m joined ∨
          (joined.pc = Host.addrOf (k + 2009) ∧
            ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data)
              (keccakInputsOf a.blocks (shape a).n).toList ∧
            Eventually (step1 Host.exe) (fun stop ↦ BuildStop k m stop ∨
              (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc chunk w,
                0 < chunk ∧
                ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
                TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
                let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
                freed = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ∧
                PacketAt rt S σb tb tlsOff x pi a hold freed m cut.data T pool wp sc w stop.data ∧
                (ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
                LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
                Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
                Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
                  (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
                    σd.live = freed.foldl List.erase σb.live ∧
                    PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
                    (ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
                    witnessBlocks ret.data.dmem (proveBuildLoc.witness m) =
                      witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
                    layoutBlocks a.layout ret.data.dmem (frameAt m 1896) =
                      layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
                    gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem)) stop)) joined)) cut))
      ⟨m, Host.addrOf (k + 118)⟩ := by
  have hsort := sortPlaced fun c hc ↦ hcodes c (List.mem_append_left _ hc)
  have n1 := R.warm_reads F
  have n2 := R.tables_reads F
  have n3 := R.layout_taken F
  have n6 := fun b hb ↦ fun h ↦ R.layout b hb (List.mem_append_right _ h)
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · by_cases h2 : 2 ≤ T
    · exact p10_two hk hcodes F C K hcpyM hpow hdropc hSr h2 hT ht hc ho hsort R.link (R.image_reads F hc.once ht h2) n2 n3 n6 hclaim R.image
    · obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
      obtain rfl : T = 1 := by omega
      exact p10_one hk hcodes F C K hcpyM hpow hdropc hSr ht hc ho hsort R.link n1
        n2 n3 n6 hclaim R.image
  · obtain ⟨h4, h5⟩ := R.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    exact p10_warm hk hcodes F C K hcpyM hpow hdropc hSr htb hoff hT hready hplaces hplaced hs hb hsort R.link
      n1 n2 n3 h4 h5 n6 hclaim R.image

/-- **The frozen P.10 follows** where each entry has what its text does not say. -/
theorem P10_of [Host]
    (hR : ∀ (rt : Runtime) (S Sr Sd Si S2 Sm : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
      (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
      (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
      Entry rt S σ tb tlsOff x pi img steps hold a m → FinishStacks rt S Sr Sd Si S2 Sm →
        BuildRest S σ tb tlsOff a m ∧ rt.budget + 51608 ≤ Sd ∧ 51888 ≤ Sd) : P10 := by
  intro rt S Sr Ss Sd Si S2 Sm k drop σ tb tlsOff x pi κ img steps hold a m hk hcodes F C K hcpyM hpow hdropc hSr
  simp only [forall_const]
  obtain ⟨R, h⟩ := hR rt S Sr Sd Si S2 Sm σ tb tlsOff x pi κ img steps hold a m F K
  exact p10 hk hcodes F C K hcpyM (hpow rfl) hdropc hSr R h

#guard_axioms P10_of
#guard_axioms p10
end ProverAsm.Wave0.Build

-- FILE P09Fz




namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul
open ProverAsm.Layout.X64.Build (Callees1856)

/-- **The frozen P.09**, for each state of the pool and each count of threads. `R`, `hpow`, `hclaim`: what the text does not
say. -/
theorem p09 [Host] {rt : Runtime} {S Sr Ss Sd Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (hk : Placed Prove.CpuProveExecution.code k) (hcodes : CodePlaced windowCode)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (C : Calls rt S Sr Ss Sd Si tb tlsOff)
    (R : BuildRest S σ tb tlsOff a m) (hpow : ProgramPowersAt σ m.dmem) (hclaim : rt.budget + 48 ≤ Sd) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m st.data) ∨ BuildStop k m st)
      ⟨m, Host.addrOf (k + 118)⟩ := by
  have n1 := R.warm_reads F
  have n2 := R.tables_reads F
  have n3 := R.layout_taken F
  have h8 : 8 ≤ S := by have := C.sortStack; omega
  obtain ⟨kt, hkt⟩ := hcodes Pool.Closure0Closure0.code (by simp [windowCode])
  obtain ⟨kj, hkj⟩ := hcodes Witness.SplitStackClosure3Closure0.code (by simp [windowCode])
  obtain ⟨ka, hka⟩ := hcodes Isa.RustcRustAlloc.code (by simp [windowCode])
  obtain ⟨kr, hkr⟩ := hcodes Runtime.ReserveCore.code (by simp [windowCode])
  obtain ⟨kf, hkf⟩ := hcodes Runtime.FinishGrowCore.code (by simp [windowCode])
  obtain ⟨kb, hkb⟩ := hcodes KeccakGkr.WitnessBlockLanesInto.code (by simp [windowCode])
  obtain ⟨kl, hkl⟩ := hcodes KeccakGkr.Closure0Closure1.code (by simp [windowCode])
  obtain ⟨kn, hkn⟩ := hcodes Keccak.WitnessXor.code (by simp [windowCode])
  have hcs : Callees1856 kr kf kb kl kn := ⟨hkr, hkf, sortPlaced hcodes, hkb, hkl, hkn⟩
  have warm : ∀ {T : Nat} {pool wp : BitVec 64} {sc : Scratches}, sc.tbs 0 = tb → sc.off = tlsOff → T < 2 ^ 64 →
      WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m st.data) ∨ BuildStop k m st)
      ⟨m, Host.addrOf (k + 118)⟩ := fun htb hoff hT W ↦
    (W.window F.args.lanesHeld F.spanBound hk hkt hkj hka hcs C.paddingStack C.malloc C.calloc C.realloc C.aligned
      C.free C.set C.tls C.tlsPlt C.drain hclaim C.drainStack).mono fun cut hx ↦ by
        rcases hx with ⟨hpc, σw, hw⟩ | hx
        · exact .inl ⟨hpc, σw, window_of_state hw W.buildPre htb hoff hT F.rows.agrees.blocksSize⟩
        · exact .inr (.inl hx.failure)
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · have W := F.coldStart h8 hpow R.link ht hc ho n1 n2 n3 R.image
    by_cases h2 : 2 ≤ T
    swap
    · obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
      obtain rfl : T = 1 := by omega
      exact warm rfl rfl hT (W.one F.link)
    have s1 := C.setupStack
    have s2 := C.paddingStack
    refine (coldCx_window W F.args.lanesHeld F.spanBound F.link (R.image_reads F hc.once ht h2) F.imageOffFrame hc hT F.dispatcher hk hkt hkj hka
      hcs C.paddingStack C.malloc C.calloc C.realloc C.aligned C.free C.set C.tls C.tlsPlt C.df C.drain hclaim
      C.drainStack (C.pool.up (Nat.le_max_left Si 8)) (Nat.le_max_right _ _) (by omega)).mono fun cut hx ↦ ?_
    rcases hx with hx | ⟨hpc, hw⟩
    · refine .inr ?_
      rcases hx with hx | hx
      · exact .inl hx.failure
      · obtain ⟨h1, s, r1, r2⟩ := PoolStopIn.run hx
        exact .inr ⟨hc.once, ⟨T, h2, ht⟩, h1, s, r1, r2⟩
    · refine .inl ⟨hpc, ?_⟩
      rcases Cx.Window.back (rt := rt) (σ0 := σ) rfl rfl hw with ⟨σw, w⟩ | ⟨σw, rt₀, σ1, p, wp, sc, i, m1, w, hB, hr, htb,
        hoff, hn⟩
      · exact ⟨σw, window_of_core w.toWindowCore W.buildPre rfl w.stackNew
          (.inl ⟨T, line, hT, w.topology, w.cold, fun q hq hx ↦ w.scratch q hq hx⟩) F.rows.agrees.blocksSize⟩
      · exact ⟨σw, window_of_core w.toWindowCore hB hr hn (dispatch_of_state w htb hoff hT) F.rows.agrees.blocksSize⟩
  · obtain ⟨h4, h5⟩ := R.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    exact warm htb hoff hT (F.startAt (cold := none) h8 R.link hpow htb hoff hready hplaces
      ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 h4 h5 R.image)

/-- **The frozen P.09 follows** where each entry has what its text does not say. -/
theorem P09_of [Host]
    (hR : ∀ (rt : Runtime) (S Sr Ss Sd Si : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
      (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
      (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
      Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
        BuildRest S σ tb tlsOff a m ∧ ProgramPowersAt σ m.dmem ∧ rt.budget + 48 ≤ Sd) : P09 :=
  fun rt S Sr Ss Sd Si _ σ tb tlsOff x pi κ img steps hold a m hk hcodes F C ↦
    have ⟨R, hp, h⟩ := hR rt S Sr Ss Sd Si σ tb tlsOff x pi κ img steps hold a m F C
    p09 hk hcodes F C R hp h

#guard_axioms p09
#guard_axioms P09_of
end ProverAsm.Wave0.Build

-- FILE EntryRunFz





namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF LayoutPre headRepr_run)

section
variable [Host] {cold : Option Nat} {rt : Runtime} {S T unit cap tlsOff : Nat} {σ σ1 : RtState}
  {pool wp cell tb buf : BitVec 64} {R : BitVec 64 → Prop} {sc : Scratches} {mx d m1 : MachineData}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {ρ κ : Nat}
  {img : MemoryImage κ} {steps : Array Step} {Block : Type}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}

local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem

/-- **The frozen `Entry`, and what the text does not say, for the state that the real run reaches at 118.** The blocks
that the caller keeps are the program's and `TABLES`' buffers. The premises up to `hrun` are those of
`At118At.to_built`. -/
theorem entry_at118
    (W : WarmBaseAt cold σ mx tb tlsOff (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (P : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb tlsOff bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hc : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt x.prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60)
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    -- the caller's: which program and rate these are, and that the seed is off the image's data
    (hstack : program.stacked.map ProverAsm.Model.Shim.kOf = (bytecodeWords x.prog).toArray) (hρ : ρ = x.rho)
    (hlate : RegionsApart (proveImage.writable ++ proveImage.cells tb) (lateObjs mx)) :
    ∃ a, Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧
      BuildRest (S + 8) σ1 tb tlsOff a m1 ∧ ProgramPowersAt σ1 m1.dmem := by
  have hX := headRepr_run Block
  obtain ⟨a, bs, C, A, -, hI, hh, hs⟩ := runIn_of_at118 h1 h hL hC hrun
  have F := h1.start_of W P hpl hT hb hc hpath h hstk C A hI
  have hold : ∀ b ∈ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ σ.live := fun b hb ↦
    (C.old b (List.mem_append_right _ (A.perm.subset (List.mem_append_right _ hb)))).1
  have hrest := h1.rest W hG h F A.layout hold
  obtain ⟨-, -, hprog, hex, hv, -, -, hpi, hr9, hr1, hr4, hobj⟩ := id h.1.1
  have prog1 := (run_at118 C hprog hex hv).2.1
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := by rw [← W.tbs]; exact W.poolReady.cellEq
  subst hcell
  have SF : StartFacts cold rt σ σ σ1 mx mx m1 tb tlsOff (S + hF.P + 8) unit R buf cap T pool wp _ sc _ (S + 8) a :=
    ⟨W, P, h.1.1.1.2.2.1, hT, hb, hc, h.2.1, h1.warm, h1.held, hI, by omega⟩
  have seed := h1.seedIn W hM hprog hpi (lateObjs_noWrap hobj)
  have hassoc : argRegions a m1 = buildReads proveBuildLoc m1 ++ a.taken ++
      traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56) := by
    unfold argRegions
    rw [List.append_assoc]
  have hbl : ∀ b ∈ bl, b ∈ σ1.live ∧ RegIn (S + 8) σ1 T pool wp (tb + addrOf workerIdDtpoffLabel) sc m1 b :=
    fun b hb ↦ by
      obtain ⟨-, k1, k2, k3⟩ := C.old b (List.mem_append_left _ hb)
      exact ⟨k1, SF.caller_in k3 k2 fun q hq ↦ (C.blks b (List.mem_append_left _ hb) q hq).1⟩
  have hla := C.rt1.2.1
  have hrate : (reg m1 .r13).toNat = ρ := by
    obtain ⟨-, -, -, -, hregs, -⟩ := id h1.layout
    rw [(hregs (.r13, fun m ↦ reg m .r9) (by simp [proveLayoutOfLoc])).trans (h1.head.args .r9 (by simp)), hr9]
  have hstackSeed : ∀ q, scratchRet m1 (S + 8) q → scratch m1 (S + 8) q ∨ Fragment.InFrag m1 2888 q := fun q hq ↦
    frameRegion_cases (Nat.lt_of_lt_of_le (show (q - (rspOf m1 - BitVec.ofNat 64 (S + 8))).toNat < S + 8 + 8 from hq)
      (show S + 8 + 8 ≤ S + 8 + 2888 by omega))
  have hsub : ∀ r ∈ proveImage.fixed ++ proveImage.writable ++ proveImage.cells tb, r ∈ imageList tb := fun r hr ↦
    (List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ (prove_sub_all.all h))
      fun h ↦ List.mem_append_right _ (prove_sub_all.cells tb h)
  have hscr : ScratchPre T sc (frameRegion (S + 8) m1 :: (buildReads proveBuildLoc m1 ++ a.taken ++
      traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56) ++ layoutBlocks a.layout m1.dmem (proveBuildLoc.layout m1) ++
      (bl ++ gPowBlocks m1.dmem) ++ seedRegions (reg mx .r8) m1)) := fun q hq ⟨r, hr, hx⟩ ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact F.scratchOff q hq ⟨_, List.mem_cons_self, hx⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rw [← hassoc] at hr
        exact F.scratchOff q hq ⟨r, List.mem_cons_of_mem _ hr, hx⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact (hbl r hr).2.1.scratch q hx hq
        · exact (SF.buffer_in hr).1.scratch q hx hq
    · exact seed.scratch q hq ⟨r, hr, hx⟩
  have hpoolOff : BlocksOffPool σ1 pool wp T sc.tbs m1.dmem (frameRegion (S + 8) m1 ::
      (buildReads proveBuildLoc m1 ++ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56) ++
      layoutBlocks a.layout m1.dmem (proveBuildLoc.layout m1) ++ (bl ++ gPowBlocks m1.dmem) ++
      seedRegions (reg mx .r8) m1)) := fun r hr q hx hq ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact F.offPool _ List.mem_cons_self q hx hq
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rw [← hassoc] at hr
        exact F.offPool r (List.mem_cons_of_mem _ hr) q hx hq
      · rcases List.mem_append.mp hr with hr | hr
        · exact (hbl r hr).2.1.shared q hx (late_shared hq)
        · exact (SF.buffer_in hr).1.shared q hx (late_shared hq)
    · exact seed.offPool r hr q hx hq
  refine ⟨a, ?_, hrest, F.tables, ?_⟩
  swap
  · rcases F.tables.2.2.2.2 with h3 | ⟨h0, -⟩
    · exact absurd (h3.2.symm.trans F.built) (by decide)
    · exact h0
  exact {
    rows := F.rows
    layout := F.layout
    admitted := F.admitted
    args := hI.at_ hh _ fun _ _ ↦ rfl
    argsStable := hI.at_ hh
    layoutOff := hI.layoutOff
    counts := hI.rows.counts
    spanBound := by obtain ⟨_, _, _, _, _, e⟩ := hs; rw [e]; exact hspan _ _ _ _ _
    bytecodeCounts := hI.rows.counters
    bytecodeCountSize := F.counters.size.trans F.rows.size.symm
    liveIn := F.liveIn
    rate := ⟨hrate.trans hρ, hρ ▸ hr1, hρ ▸ hr4⟩
    seed := ⟨seed.slot, by have := seed.iv; rwa [hstack] at this, seed.pi⟩
    seedBounds := ⟨seed.noWrap _ List.mem_cons_self, seed.noWrap _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    seedOff := fun q hq ↦ by
      have hq : InRegions (seedRegions (reg mx .r8) m1) q := hq
      rw [h1.seedRegions_eq] at hq
      obtain ⟨-, k1, k2, k3, -⟩ := h1.late q hq
      exact ⟨k1.1, fun hx ↦ (hstackSeed q hx).elim k2 k3, k3, fun hx ↦ hlate q hx hq, k1.2⟩
    frame := F.frame
    stackOffLive := F.stackOffLive
    align := F.align
    df := F.df
    runtime := F.runtime
    dispatcher := (F.ready.tls 0 W.pos).2.2.2.2.1.trans F.tbs
    link := F.link.prove
    file := fileAt_sub F.file
    fillsPlaced := fillRodata_placed F.link.link
    powersConst := ⟨gPowersConst_word F.file, gPowersConst_align F.link.link⟩
    loader := loaderAt_sub F.loader
    image := fun r hr ↦ F.image r (hsub r hr)
    imageOffFrame := fun q ⟨r, hr, hq⟩ ↦ F.imageOffFrame q ⟨r, hsub r hr, hq⟩
    hole := F.hole
    tables := F.tables
    inTask := F.inTask
    owned := fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · exact F.owned b hb
      · exact (List.mem_append.mp hb).elim (fun h ↦ (hbl b h).1) fun h ↦ gPow_live F.tables h
    holdOff := fun q ⟨b, hb, hq⟩ ⟨r, hr, hx⟩ ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · refine hC.new b hb ?_
        rw [live_eq hla (hbl b hb).1 (hI.live r hr) hq hx]
        exact A.perm.subset hr
      · exact F.tablesOff q ⟨b, hb, hq⟩ ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hx⟩
    programOwned := by
      obtain ⟨⟨p, ⟨cp, hv0, hv1, hv2, hle, -⟩, -⟩, -⟩ := progAt_of_programAt prog1 fun b hb ↦
        (C.old b (List.mem_append_left _ hb)).2.2.1
      have hpos := C.count
      rw [wordOf_usizeAt hv2] at hpos
      have w0 : wordOf m1.dmem (reg mx .rsi) 8 = cp := wordOf_usizeAt hv0
      have hcf : ProverAsm.Model.End.fieldOf m1.dmem (reg mx .rsi) 0 = cp := by
        show wordOf m1.dmem (reg mx .rsi + BitVec.ofNat 64 (8 * 0)) 8 = cp
        rw [Nat.mul_zero, BitVec.add_zero]
        exact w0
      refine List.mem_append_left _ ?_
      rw [C.program, prog1.2.2]
      unfold ProverAsm.Model.End.programBlocks vecBlock
      simp only [List.append_assoc]
      refine List.mem_append_left _ ?_
      unfold ProverAsm.Model.End.vecBlock
      rw [hcf, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), w0]
      exact List.mem_singleton_self _
    tablesOwned := fun b hb ↦ List.mem_append_right _ hb
    frameOff := hassoc ▸ F.frameOff
    regions := hassoc ▸ F.regions
    inputsOff := fun p hp ↦ by
      rcases hI.inputs p hp with hx | hx
      · obtain ⟨k1, k2⟩ := SF.off_stack hx.stack
        exact ⟨hx.own, k1, fun hq ↦ absurd (rsp_frag hq) k2⟩
      · have hfr : Fragment.InFrag m1 2888 p := by
          obtain ⟨i, hi, rfl⟩ := range_offset hx
          have : proveBuildLoc.layout m1 + BitVec.ofNat 64 i = rspOf m1 + BitVec.ofNat 64 (2432 + i) := by
            rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
          rw [this]
          exact rsp_frag (inRange_offset (by omega))
        refine ⟨(hI.frame p hfr).2.1, fun hq ↦ ?_, fun _ ↦ hx⟩
        obtain ⟨i, hi, rfl⟩ := range_offset hx
        have e1 : proveBuildLoc.layout m1 + BitVec.ofNat 64 i - (rspOf m1 - BitVec.ofNat 64 (S + 8)) =
            BitVec.ofNat 64 (S + 8 + (2432 + i)) := by
          rw [show proveBuildLoc.layout m1 = rspOf m1 + BitVec.ofNat 64 2432 from rfl, BitVec.ofNat_add (S + 8),
            BitVec.ofNat_add 2432]
          ring
        have hq : (proveBuildLoc.layout m1 + BitVec.ofNat 64 i - (rspOf m1 - BitVec.ofNat 64 (S + 8))).toNat < S + 8 + 8 :=
          hq
        have t1 := F.runtime.1.1
        have t2 := F.frame.top
        unfold NoWrap at t2
        rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hq
        omega
    dispatch := by
      rcases cold with _ | n
      · refine .inr ⟨T, pool, wp, sc, F.tbs, F.offEq, ?_, F.ready, F.places,
          ⟨F.placed.scratch, F.placed.starts, F.placed.tables, F.placed.buffers⟩, hscr, hpoolOff⟩
        by_cases hT2 : 2 ≤ T
        · obtain ⟨-, -, -, -, -, -, -, -, -, -, hn, -⟩ := (F.ready.1.2.1 hT2).pool
          unfold NoWrap workerBytes at hn
          omega
        · omega
      · obtain ⟨hn, line, rfl, hcold, -⟩ := hG
        obtain ⟨rfl, hno⟩ := F.ready
        have himg := image_stack W rfl
        refine .inl ⟨n, line, hn, hno.1,
          h1.coldAt hX h (fun r hr q hq ↦ ((himg r hr).2 q hq).2.2) hcold F.link.prove, fun q hq ↦ hscr q ?_⟩
        obtain ⟨r, hr, hq⟩ := hq
        exact ⟨r, by simpa [Scratches.regions, coldScratch] using hr, hq⟩ }

/-- **The frozen `Entry` in `cpu::prove`'s run**, with a pool that is set up at the call or with none: each state at 118
that the run reaches from the call has it. The premises are those of `prove_execution_to_ood_shared`, `hstack` and `hρ`. -/
theorem entry_shared {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData} {n : Nat}
    (h : SharedEntry (runRepr Block) rt tb cell tlsOff σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb tlsOff n unit R buf cap m0)
    (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q) (hu : HoleUnmapped m0.dmem)
    (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (hb : TablesBuilt mx.dmem) (hc : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt x.prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60)
    (hstack : program.stacked.map ProverAsm.Model.Shim.kOf = (bytecodeWords x.prog).toArray) (hρ : ρ = x.rho) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb tlsOff (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      ∀ d σ1 m1, At118At cold rt (warmHold σ tb T pool wp sc mx.dmem) mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1 →
        ∃ a, Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧
          BuildRest (S + 8) σ1 tb tlsOff a m1 ∧ ProgramPowersAt σ1 m1.dmem := by
  obtain ⟨cold, T, pool, wp, sc, W, hT, hpre, hpl, hG, hP⟩ := pool_shared h himg hZ hu hpath ht
  have hK := h.coldCaller himg hZ fun r hr q hq ↦ ((image_stack W rfl r hr).2 q hq).2.1
  exact ⟨cold, T, pool, wp, sc, W, fun d σ1 m1 h1 ↦ entry_at118 W hP hpl hG hT hb hc hpath hpre hstk hL hM hC hrun hspan
    h1 hstack hρ hK.late⟩

end

/-- **A program of one instruction**: the contract of the C library's allocator lets the counts' block of 4 bytes be at
an address that is 4 modulo 8, and `Vec32At` accepts it. The trace's `TraceAt` asks no more of this buffer. -/
theorem one_instruction {d : DataMem} {a : BitVec 64}
    (h0 : ProverAsm.Statement.Commit.UsizeAt d a 1) (h1 : ProverAsm.Statement.Commit.UsizeAt d (off a 8) 4100)
    (h2 : ProverAsm.Statement.Commit.UsizeAt d (off a 16) 1) :
    ProverAsm.Runtime.MallocAligned (4 * 1) 4100#64 ∧ (4100#64).toNat % 8 = 4 ∧ Vec32At d a 4100#64 1 := by
  refine ⟨fun k hk h ↦ ?_, by decide, 1, h0, h1, h2, le_refl _, by decide, by decide, by decide⟩
  interval_cases k <;> simp_all

#guard_axioms entry_at118
#guard_axioms entry_shared
end ProverAsm.Wave0.Build

-- FILE proposal
/-!
# PROPOSAL, not a frozen target: P.09 and P.10 with the premises that their text lacks

Each statement is the text of `drafts/wave0/Build.lean` (30b2d2b98bf2) with ONE line more, after `Calls`. `Entry`, `Calls`, `FinishStacks`, both conclusions and
the stops are the frozen ones. `BuildRest` is a definition of main (`ProverAsm/Contract/Prove/EntryRest.lean`).
-/
namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverX64V3Clmul

def P09Corrected [Host] : Prop :=
  ∀ (rt : Runtime) (S Sr Ss Sd Si k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
    Placed Prove.CpuProveExecution.code k → CodePlaced windowCode →
    Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
    BuildRest S σ tb tlsOff a m → ProgramPowersAt σ m.dmem → rt.budget + 48 ≤ Sd →
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m st.data) ∨ BuildStop k m st)
      ⟨m, Host.addrOf (k + 118)⟩

def BuildReturnCorrected [Host] (prepared : Bool) : Prop :=
  ∀ (rt : Runtime) (S Sr Ss Sd Si S2 Sm k drop : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
    Placed Prove.CpuProveExecution.code k → CodePlaced (windowCode ++ finishCode) →
    Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
    BuildRest S σ tb tlsOff a m → rt.budget + 51608 ≤ Sd → 51888 ≤ Sd →
    FinishStacks rt S Sr Sd Si S2 Sm → MemcpySpec Sm → (prepared = true → ProgramPowersAt σ m.dmem) →
    Placed Execute.TraceTraceTrace.code drop → Sr + 56 ≤ S →
    Eventually (step1 Host.exe) (fun cut ↦ BuildStop k m cut ∨
      (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
        Eventually (step1 Host.exe) (fun joined ↦ BuildStop k m joined ∨
          (joined.pc = Host.addrOf (k + 2009) ∧
            ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data)
              (keccakInputsOf a.blocks (shape a).n).toList ∧
            Eventually (step1 Host.exe) (fun stop ↦ BuildStop k m stop ∨
              (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc chunk w,
                0 < chunk ∧
                ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
                TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
                let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
                freed = traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ∧
                PacketAt rt S σb tb tlsOff x pi a hold freed m cut.data T pool wp sc w stop.data ∧
                (prepared = true → ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
                LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
                Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
                Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
                  (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
                    σd.live = freed.foldl List.erase σb.live ∧
                    PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
                    (prepared = true → ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
                    witnessBlocks ret.data.dmem (proveBuildLoc.witness m) =
                      witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
                    layoutBlocks a.layout ret.data.dmem (frameAt m 1896) =
                      layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
                    gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem)) stop)) joined)) cut))
      ⟨m, Host.addrOf (k + 118)⟩

def P10Corrected [Host] : Prop := BuildReturnCorrected true

theorem p09_corrected [Host] : P09Corrected :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hcodes F C R hpow hclaim ↦ p09 hk hcodes F C R hpow hclaim

theorem p10_corrected [Host] : P10Corrected := by
  intro rt S Sr Ss Sd Si S2 Sm k drop σ tb tlsOff x pi κ img steps hold a m hk hcodes F C R h1 h2 K hcpyM hpow hdropc hSr
  simp only [forall_const]
  exact p10 hk hcodes F C K hcpyM (hpow rfl) hdropc hSr R ⟨h1, h2⟩

/-- The corrected statements ask more, so the frozen ones imply them. -/
theorem P09.corrected [Host] (h : P09) : P09Corrected :=
  fun rt S Sr Ss Sd Si k σ tb tlsOff x pi κ img steps hold a m hk hc F C _ _ _ ↦ h rt S Sr Ss Sd Si k σ tb tlsOff x pi κ img steps hold a m hk hc F C

theorem P10.corrected [Host] (h : P10) : P10Corrected :=
  fun rt S Sr Ss Sd Si S2 Sm k drop σ tb tlsOff x pi κ img steps hold a m hk hc F C _ _ _ ↦
    h rt S Sr Ss Sd Si S2 Sm k drop σ tb tlsOff x pi κ img steps hold a m hk hc F C

#print axioms p09_corrected
#print axioms p10_corrected
#print axioms entry_shared
end ProverAsm.Wave0.Build
