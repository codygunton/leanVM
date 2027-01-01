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
import ProverAsm.Contract.Prove.Handoff.PacketRun
import ProverAsm.Contract.Prove.EntryRest
import ProverX64V3Clmul.Execute.ExecOnce.WholeImageOf

/-!
# The frozen P.09 and P.10, word for word, and what form B gives up

The frozen texts (`drafts/wave0/Build.lean` at `30b2d2b98bf2`, `P09` line 354, `P10 := BuildReturn true` line 470; `drafts/w0-land/p0910/FROZEN.md`)
are ported here unchanged: the names that main lacks (`windowCode`, `finishCode`, `CodePlaced`, `Calls`, `FinishStacks`, `BuildStop`, `P09`, `BuildReturn`,
`P10`) as in the drafts, with comments `-- B:` at the clauses where form B (`Shim/P0910/BuildStatement.lean`) is meant to differ. The names that main
has with the same words (`Entry`, `WindowAt`, `PacketAt`, `SeedAt`, `PoolPlacementAt`, `DispatchAt`, `ImageOff`, `AllocationStop`, `ProgramPowersAt`,
`PowersKept`, `shape`, `stateBase`, `stackBase`) are main's (`Contract/Prove/Handoff/Defs.lean`). Three definitions below them have another meaning than at
the frozen base `eb503720c489`: `TraceAt` and `LinkOk` say less, `PoolPlaces` says more (DECISION.md, Appendix 3).

**The derivation.** Form B's end (`prove_build_each`) speaks of the states that one execution from Prove's call reaches; the frozen texts speak of every
state at 118 with `Entry`. So they follow from form B's own run after 118, the one that `prove_build_each` uses once its execution is at 118
(`BuildStart.retained`, which applies `packets_retained_all_ends`; here `packets_run`, the same run without the memory that the process keeps). That run
asks at 118 what form B has there as conclusions and the frozen texts do not have: the clauses of `BuildRest`, the stacks of `ColdLibs`, the placed code
`RunCode`, and for P.09 `ProgramPowersAt`. Each is a named field of `P09Gaps` and `P10Gaps`, with the frozen clause it stands for.

- `p09_frozen_at`, **`p09_frozen`**: the frozen `P09` from `packets_run` and `P09Gaps`;
- `p10_frozen_at`, **`p10_frozen`**: the frozen `P10` from `packets_run` and `P10Gaps`.

No premise of the frozen texts is dropped. Some are not used (the sort's stack and contract, `drainHole`, the drop's placement, `Sr + 56 ≤ S`, ...).
-/

namespace ProverAsm.Wave0.Build.Frozen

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


open ProverAsm.Contract.Prove.Handoff (Entry WindowAt PacketAt AllocationStop ProgramPowersAt PowersKept shape stateBase stackBase)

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

/-- P.04/P.05 call obligations through the pre-writer cut. `Sr` is the actual
runtime budget used by `LoneLib`. The 136 bytes are the reserve/`finish_grow`
frames, and 1408 covers the padding transpose's frame and call slot.
`sort` is the proof-side `ipnsort_hole` supplier on the placed sort, not an
external primitive. P.05 `P05HoleWait` supplies the same drain contract on the
runtime extended with unmapped hole bytes, not on arbitrary runtimes. -/
structure Calls [Host] (rt : Runtime) (S Sr Ss Sd Si : Nat) (tb : BitVec 64) (tlsOff : Nat) : Prop where
  -- B: form B takes the library as `ProveLibrary` (`RuntimeContracts` at the budget, `DfKept`, the worker's stack) from Prove's call,
  -- not these per-function contracts at 118. `frozen_libs` below builds the build's `ColdLibs` from these; what they lack is named there.
  libBudget : Sr = rt.budget
  reserveStack : Sr + 136 ≤ S
  sortStack : Ss + 8 ≤ S
  drainStack : Sd + drainFrame + 8 ≤ S
  setupStack : Si + 8 ≤ S
  paddingStack : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S
  drainBudget : rt.budget ≤ Sd + drainFrame
  drainMin : 40 ≤ Sd
  -- B: the same premise (`ProveLibrary.df`). A process with this machine's glibc does not meet it.
  df : DfKept
  malloc : MallocSpec rt Sr
  calloc : CallocSpec rt Sr
  realloc : ReallocSpec rt Sr
  aligned : PosixMemalignSpec rt Sr
  free : FreeSpec rt Sr
  copy : MemcpySpec rt Sr
  moveBytes : MemmoveSpec rt Sr
  set : MemsetSpec rt Sr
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

/-- P.05's existing named setup-stop scope on initially cold `POOL`, in
addition to the guarded allocation cut. Tie the stop to a real POOL
initializer reached from this build entry; TOPOLOGY was already detected.
The inner setup stop is not a classification of the OS failure. -/
-- B: form B names this stop `StopEntry` (`ExecOnce/ProveBuildEach.lean`), with the same clauses; main's `Handoff.BuildStop` is
-- another text (the setup's stop as `PoolStopIn`), from which `buildStop_of` below gives this one.
def BuildStop [Host] (rt : ProverAsm.Runtime.Runtime) (k : Nat) (entry : MachineData) (st : MachineState) : Prop :=
  AllocationStop st ∨
    (PoolUninit entry.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T entry.dmem) ∧
      ProverX64V3Clmul.DispKit.SetupStop (ProverX64V3Clmul.Runtime.holeRt rt entry.dmem) st ∧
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
    -- B: form B has no premise at 118. It starts at Prove's call (the shim's entry), and `Entry` at 118 is one of its conclusions
    -- (`BuildStart`), with `BuildRest` and `ProgramPowersAt` beside it. So form B says nothing of a state at 118 that no run from
    -- Prove's call reaches, which this text covers. `Entry` is main's `Handoff.Entry`, the same words as the frozen one; below it
    -- `LinkOk` (`ImageLink`) and `TraceAt` say less and `PoolPlaces` says more than at `eb503720c489` (DECISION.md, Appendix 3).
    Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
    Eventually (step1 Host.exe) (fun st ↦
      -- B: the same window and stops, on the places of one execution (`BuildPlaces`); form B also has the case that the execution
      -- never reaches 118 (`EarlyBack`, `LateBack`, `RunStop`).
      (st.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m st.data) ∨ BuildStop rt k m st)
      ⟨m, Host.addrOf (k + 118)⟩

/-- P.10 target shape. `prepared = true` consumes the upstream constructor
receipt and demands completed powers unconditionally at both successful
handoffs. The core preservation relation also states what happens when only
`GPowTablesAt` is known. `prepared` is not a machine flag or runtime choice. -/
def BuildReturn [Host] (prepared : Bool) : Prop :=
  ∀ (rt : Runtime) (S Sr Ss Sd Si S2 Sm k drop : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
    Placed Prove.CpuProveExecution.code k → CodePlaced (windowCode ++ finishCode) →
    -- B: as in `P09`: no premise at 118; `Entry`, `BuildRest` and `ProgramPowersAt` are conclusions of form B's run from Prove's call.
    Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
    -- B: form B's stacks follow from two bounds in the library's budget (`proveLibrary_of_stacks`): the claim has
    -- `rt.budget + 51888` bytes, more than `FinishStacks.fillClaim` asks (`P10Gaps` names the difference).
    FinishStacks rt S Sr Sd Si S2 Sm → MemcpySpec rt Sm → (prepared = true → ProgramPowersAt σ m.dmem) →
    Placed Execute.TraceTraceTrace.code drop → Sr + 56 ≤ S →
    Eventually (step1 Host.exe) (fun cut ↦ BuildStop rt k m cut ∨
      (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
        Eventually (step1 Host.exe) (fun joined ↦ BuildStop rt k m joined ∨
          (joined.pc = Host.addrOf (k + 2009) ∧
            ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data)
              (keccakInputsOf a.blocks (shape a).n).toList ∧
            Eventually (step1 Host.exe) (fun stop ↦ BuildStop rt k m stop ∨
              (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc chunk w,
                0 < chunk ∧
                ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
                -- B: main's `TraceAt` asks the counts' buffer aligned to 4, not 8 (DECISION.md, Appendix 3): it says less here.
                TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
                let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
                freed = traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ∧
                -- B: main's `PoolPlaces`, inside `PacketAt`, has `WordsOff` more (DECISION.md, Appendix 3): it says more here.
                PacketAt rt S σb tb tlsOff x pi a hold freed m cut.data T pool wp sc w stop.data ∧
                (prepared = true → ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
                LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
                Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
                Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
                  (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
                    σd.live = freed.foldl List.erase σb.live ∧
                    PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
                    -- B: form B's 2658 also has `AtCommit`, all that the next stage gets.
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


/-! ## What form B's run from 118 asks beside the frozen premises -/

open ProverAsm.Contract.Prove.Handoff (Entry WindowAt PacketAt AllocationStop ProgramPowersAt PowersKept shape stateBase stackBase
  PacketCuts packets_run BuildStopOf)
open ProverAsm.Contract.Prove.EntryImage (BuildRest WideImage BuildLink ColdLibs imageList warmList callerObjs PoolStopIn proveImageAll)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)

/-- **What the run from 118 asks for P.09 that the frozen premises do not give.** Each field is one clause, with the frozen clause it stands for. -/
structure P09Gaps [Host] (rt : Runtime) (S Sr Sd Si k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) : Prop where
  /-- The placed code of the whole run (`RunCode`): frozen `Placed Prove.CpuProveExecution.code k` and `CodePlaced windowCode` name fewer functions
  (not the shim, `cpu::prove`, `execute_with`, the fills, the layout, the commitment, the drops). -/
  code : RunCode k
  /-- `ColdLibs.si8`: `POOL`'s setup has 8 bytes of stack at least. Frozen `Calls.setupStack` bounds `Si` from above only. -/
  setupMin : 8 ≤ Si
  /-- `ColdLibs.budget`, `.claim`, `.linear`: a worker's stack `S2` for the claim's calls. Frozen: only in P.10's `FinishStacks` (`workerBudget`,
  `claim`, `linear`); P.09 has none. -/
  worker : ∃ S2, rt.budget ≤ S2 ∧ S2 + 2728 ≤ Sd ∧ ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328
  /-- `ColdLibs.fillB`: the claim's stack for the fills. FROZEN.md goal 2: P.09's walk needs `rt.budget + 48 ≤ Sd`; the run from 118 bundles the
  stacks of the whole build and asks this. Frozen `Calls.drainBudget` gives `rt.budget ≤ Sd + drainFrame` only. -/
  fillClaim : rt.budget + 51608 ≤ Sd
  /-- `ColdLibs.fillS`: the same, for the KECCAK fill's worker. Frozen: `Calls.drainMin` gives `40 ≤ Sd` only. -/
  fillWorker : 51888 ≤ Sd
  /-- `ColdLibs.fillD`: frozen only in P.10's `FinishStacks.fillDrain`. -/
  fillDrain : 72464 + Sd + drainFrame + 8 ≤ S
  /-- `ColdLibs.fillL`: frozen only in P.10's `FinishStacks.fillLib`. -/
  fillLib : Sr + 72464 + 8 ≤ S
  /-- `ColdLibs.fillI`: frozen only in P.10's `FinishStacks.fillInit`. -/
  fillInit : Si + 72464 + 8 ≤ S
  /-- `TABLES` is built (`COMPLETE`). FROZEN.md goal 11: P.10 has it (`prepared`), P.09 not. -/
  powers : ProgramPowersAt σ m.dmem
  /-- `WideImage.link`: the link of the whole image `proveImageAll`. Frozen `Entry.link` is for `proveImage`. FROZEN.md goal 10. -/
  imageLink : ImageLink proveImageAll tb
  /-- `WideImage.file`: the whole image's bytes. Frozen `Entry.file` is for `proveImage`. FROZEN.md goal 9. -/
  imageFile : FileAt proveImageAll m.dmem
  /-- `WideImage.image`: the whole image mapped and off the runtime. Frozen `Entry.image` (`ImageOff`) is for `proveImage`. FROZEN.md goal 9. -/
  imageMapped : ∀ r ∈ imageList tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  /-- `WideImage.imageOffFrame`: the whole image off the frame. Frozen `Entry.imageOffFrame` is for `proveImage`. FROZEN.md goal 9. -/
  imageOffFrame : RegionsApart (imageList tb) [(rspOf m - BitVec.ofNat 64 S, S + 2888)]
  /-- `BuildRest.link`: the build's read-only data apart from the two vtables of a thread's start (a fact of the linked file). FROZEN.md goal 10. -/
  buildLink : BuildLink
  /-- `BuildRest.record`: with a pool, the dispatcher's thread record is off the caller's three objects. FROZEN.md goal 7. -/
  record : ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff →
    PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem → 2 ≤ T →
    ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
    RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (callerObjs m)
  /-- `BuildRest.objs`: the caller's three objects are off what a run with a pool uses of the image, and off `TABLES`. FROZEN.md goal 4. -/
  objs : ∀ q, InRegions (callerObjs m) q → ¬ InRegions (warmList tb) q ∧ ¬ InRegions (gPowBlocks m.dmem) q
  /-- `BuildRest.setup`: with no pool and two threads or more, the three objects are off the whole image. FROZEN.md goal 5. -/
  setup : PoolUninit m.dmem → ∀ T, TopologyAt T m.dmem → 2 ≤ T → RegionsApart (imageList tb) (callerObjs m)
  /-- `BuildRest.tables`: no buffer of `TABLES` is the program's block or one of the layout's. FROZEN.md goal 6. -/
  tables : ∀ b ∈ gPowBlocks m.dmem, b ≠ vecBlock m.dmem (proveBuildLoc.program m) 48 ∧
    b ∉ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)
  /-- `BuildRest.layout`: no block of the layout is one that the build or the trace's drop frees. FROZEN.md goal 3. -/
  layout : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
    b ∉ a.taken ++ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56)
  /-- `BuildRest.threads`: a worker's thread-local bytes are off what the image fixes. FROZEN.md goal 8. -/
  threads : ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff →
    PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem →
    ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q

/-- **What the run from 118 asks for P.10 that the frozen premises do not give.** The stacks of `FinishStacks` and `ProgramPowersAt` are there. -/
structure P10Gaps [Host] (rt : Runtime) (S Sd Si k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) : Prop where
  /-- As `P09Gaps.code`; frozen `CodePlaced (windowCode ++ finishCode)` names fewer functions. -/
  code : RunCode k
  /-- As `P09Gaps.setupMin`. -/
  setupMin : 8 ≤ Si
  /-- `ColdLibs.fillB`. FROZEN.md goal 1: frozen `FinishStacks.fillClaim` asks `rt.budget + 4312 ≤ Sd` only. -/
  fillClaim : rt.budget + 51608 ≤ Sd
  /-- `ColdLibs.fillS`. FROZEN.md goal 1: frozen `Calls.drainMin` gives `40 ≤ Sd` only. -/
  fillWorker : 51888 ≤ Sd
  /-- As `P09Gaps.imageLink`. FROZEN.md goal 10. -/
  imageLink : ImageLink proveImageAll tb
  /-- As `P09Gaps.imageFile`. FROZEN.md goal 9. -/
  imageFile : FileAt proveImageAll m.dmem
  /-- As `P09Gaps.imageMapped`. FROZEN.md goal 9. -/
  imageMapped : ∀ r ∈ imageList tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  /-- As `P09Gaps.imageOffFrame`. FROZEN.md goal 9. -/
  imageOffFrame : RegionsApart (imageList tb) [(rspOf m - BitVec.ofNat 64 S, S + 2888)]
  /-- As `P09Gaps.buildLink`. FROZEN.md goal 10. -/
  buildLink : BuildLink
  /-- As `P09Gaps.record`. FROZEN.md goal 7. -/
  record : ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff →
    PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem → 2 ≤ T →
    ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
    RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (callerObjs m)
  /-- As `P09Gaps.objs`. FROZEN.md goal 4. -/
  objs : ∀ q, InRegions (callerObjs m) q → ¬ InRegions (warmList tb) q ∧ ¬ InRegions (gPowBlocks m.dmem) q
  /-- As `P09Gaps.setup`. FROZEN.md goal 5. -/
  setup : PoolUninit m.dmem → ∀ T, TopologyAt T m.dmem → 2 ≤ T → RegionsApart (imageList tb) (callerObjs m)
  /-- As `P09Gaps.tables`. FROZEN.md goal 6. -/
  tables : ∀ b ∈ gPowBlocks m.dmem, b ≠ vecBlock m.dmem (proveBuildLoc.program m) 48 ∧
    b ∉ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)
  /-- As `P09Gaps.layout`. FROZEN.md goal 3. -/
  layout : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
    b ∉ a.taken ++ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56)
  /-- As `P09Gaps.threads`. FROZEN.md goal 8. -/
  threads : ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff →
    PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem →
    ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q

section
variable [Host] {rt : Runtime} {S Sr Ss Sd Si S2 Sm k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}

/-- The loader's part of the whole image, from `Entry.loader`: the rest of `proveImageAll` is read-only objects. -/
theorem loader_all {m : MachineData} (h : LoaderAt proveImage tlsOff m) : LoaderAt proveImageAll tlsOff m where
  got l hl := h.got l (ProverX64V3Clmul.Execute.ExecOnce.proveAll_sameRest.got l hl)
  weak l hl := h.weak l (ProverX64V3Clmul.Execute.ExecOnce.proveAll_sameRest.weak l hl)
  tls l hl := h.tls l (ProverX64V3Clmul.Execute.ExecOnce.proveAll_sameRest.tls l hl)
  scratch := h.scratch
  cxa := h.cxa

/-- **The build's library and stacks from `Calls`** and the stacks that it lacks. -/
theorem libs_of_calls (C : Calls rt S Sr Ss Sd Si tb tlsOff) (hcpyM : MemcpySpec rt Sm) (h8 : 8 ≤ Si) (hcopyM : Sm + 488 ≤ S)
    (hb : rt.budget ≤ S2) (hc : S2 + 2728 ≤ Sd) (hl : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328)
    (fB : rt.budget + 51608 ≤ Sd) (fS : 51888 ≤ Sd) (fD : 72464 + Sd + drainFrame + 8 ≤ S) (fL : Sr + 72464 + 8 ≤ S)
    (fI : Si + 72464 + 8 ≤ S) : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff := by
  have e := C.libBudget
  subst e
  have mem : ProverAsm.Runtime.MemSpecs rt rt.budget := {
    copy := C.copy
    move := C.moveBytes
    fill := C.set
    cmp := C.cmp }
  have lone : ProverAsm.Runtime.LoneLib rt tb := {
    mem := mem
    plt := C.tlsPlt
    tls := C.tls
    cxa := C.cxa
    memalign := C.aligned
    malloc := C.malloc
    calloc := C.calloc
    free := C.free
    realloc := C.realloc }
  exact {
    malloc := C.malloc
    calloc := C.calloc
    realloc := C.realloc
    aligned := C.aligned
    free := C.free
    memset := C.set
    memcpy := C.copy
    memcpyM := hcpyM
    mem := mem
    tls := C.tls
    plt := C.tlsPlt
    drain := C.drain
    lone := lone
    df := C.df
    pool := C.pool
    si8 := h8
    si := C.setupStack
    pad := C.paddingStack
    copyM := hcopyM
    budget := hb
    claim := hc
    linear := hl
    fillB := fB
    fillS := fS
    fillD := fD
    fillL := fL
    fillI := fI }

/-- **Main's stop of the build gives the frozen one**: the setup's stop as `PoolStopIn` is a named end of the setup that runs from 118 and from the setup's
entry reach. -/
theorem buildStop_of {st : MachineState} (h : BuildStopOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt k tb tlsOff m st) : BuildStop rt k m st :=
  h.imp_right fun ⟨h1, h2, _, _, hp⟩ ↦ let ⟨hs, m', r1, r2⟩ := PoolStopIn.run hp; ⟨h1, h2, hs, m', r1, r2⟩

/-- The build's `ColdLibs` give `ColdLibsDf`: `POOL`'s setup returns with the flag clear, from `DfKept`. -/
private theorem coldLibsDf_of {Sr Sd S2 Sm Si : Nat} (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff) :
    ProverAsm.Contract.Prove.EntryImage.ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff :=
  { B with df := ProverX64V3Clmul.DispKit.PoolInitEnds.of_spec B.df B.pool }

/-- **The frozen P.09 at one entry**, from the run after 118 and the clauses that the frozen text does not give (`P09Gaps`). -/
theorem p09_frozen_at (_hk : Placed Prove.CpuProveExecution.code k) (_hcodes : CodePlaced windowCode)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (C : Calls rt S Sr Ss Sd Si tb tlsOff) (G : P09Gaps rt S Sr Sd Si k σ tb tlsOff a m) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m st.data) ∨ BuildStop rt k m st)
      ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨S2, h1, h2, h3⟩ := G.worker
  have B := libs_of_calls C C.copy G.setupMin (by have := C.paddingStack; have := C.libBudget; omega) h1 h2 h3 G.fillClaim G.fillWorker
    G.fillDrain G.fillLib G.fillInit
  have W : WideImage S σ tb tlsOff m := {
    link := G.imageLink
    file := G.imageFile
    loader := loader_all F.loader
    image := G.imageMapped
    imageOffFrame := G.imageOffFrame }
  have R : BuildRest S σ tb tlsOff a m := {
    image := W
    link := G.buildLink
    record := G.record
    objs := G.objs
    setup := G.setup
    tables := G.tables
    layout := G.layout
    threads := G.threads }
  exact (packets_run G.code F (coldLibsDf_of B) G.powers R).mono fun _ h ↦ h.elim (fun h ↦ .inr (buildStop_of h)) fun ⟨hpc, σw, hw, _⟩ ↦ .inl ⟨hpc, σw, hw⟩

/-- **The frozen P.10 at one entry**, from the run after 118 and the clauses that the frozen text does not give (`P10Gaps`). -/
theorem p10_frozen_at {drop : Nat} (_hk : Placed Prove.CpuProveExecution.code k) (_hcodes : CodePlaced (windowCode ++ finishCode))
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (C : Calls rt S Sr Ss Sd Si tb tlsOff)
    (K : FinishStacks rt S Sr Sd Si S2 Sm) (hcpyM : MemcpySpec rt Sm) (hpow : ProgramPowersAt σ m.dmem)
    (_hdrop : Placed Execute.TraceTraceTrace.code drop) (_hSr : Sr + 56 ≤ S) (G : P10Gaps rt S Sd Si k σ tb tlsOff a m) :
    Eventually (step1 Host.exe) (PacketCuts rt S k σ tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  have B := libs_of_calls C hcpyM G.setupMin K.memoryCopy K.workerBudget K.claim K.linear G.fillClaim G.fillWorker K.fillDrain K.fillLib K.fillInit
  have W : WideImage S σ tb tlsOff m := {
    link := G.imageLink
    file := G.imageFile
    loader := loader_all F.loader
    image := G.imageMapped
    imageOffFrame := G.imageOffFrame }
  have R : BuildRest S σ tb tlsOff a m := {
    image := W
    link := G.buildLink
    record := G.record
    objs := G.objs
    setup := G.setup
    tables := G.tables
    layout := G.layout
    threads := G.threads }
  exact packets_run G.code F (coldLibsDf_of B) hpow R

end

/-- **The frozen `P09`**, where each entry has the clauses of `P09Gaps`. -/
theorem p09_frozen [Host]
    (G : ∀ (rt : Runtime) (S Sr Ss Sd Si k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
      (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
      (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
      Placed Prove.CpuProveExecution.code k → CodePlaced windowCode →
      Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff → P09Gaps rt S Sr Sd Si k σ tb tlsOff a m) : P09 :=
  fun rt S Sr Ss Sd Si k σ tb tlsOff x pi κ img steps hold a m hk hc F C ↦
    p09_frozen_at hk hc F C (G rt S Sr Ss Sd Si k σ tb tlsOff x pi κ img steps hold a m hk hc F C)

/-- **The frozen `P10`**, where each entry has the clauses of `P10Gaps`. -/
theorem p10_frozen [Host]
    (G : ∀ (rt : Runtime) (S Sr Ss Sd Si S2 Sm k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
      (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
      (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
      Placed Prove.CpuProveExecution.code k → CodePlaced (windowCode ++ finishCode) →
      Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
      FinishStacks rt S Sr Sd Si S2 Sm → P10Gaps rt S Sd Si k σ tb tlsOff a m) : P10 := by
  intro rt S Sr Ss Sd Si S2 Sm k drop σ tb tlsOff x pi κ img steps hold a m hk hcodes F C K hcpyM hpow hdrop hSr
  have h := p10_frozen_at hk hcodes F C K hcpyM (hpow rfl) hdrop hSr (G rt S Sr Ss Sd Si S2 Sm k σ tb tlsOff x pi κ img steps hold a m hk hcodes F C K)
  refine h.mono fun cut h ↦ h.imp buildStop_of fun ⟨hpc, σw, hw, h⟩ ↦ ⟨hpc, σw, hw, h.mono fun joined h ↦ h.imp buildStop_of fun ⟨hpc, hks, h⟩ ↦
    ⟨hpc, hks, h.mono fun stop h ↦ h.imp buildStop_of fun ⟨hpc, h⟩ ↦ ⟨hpc, ?_⟩⟩⟩
  obtain ⟨σb, T, pool, wp, sc, chunk, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨σb, T, pool, wp, sc, chunk, w, h1, h2, h3, h4, h5, fun _ ↦ h6, h7, h8,
    h9.mono fun _ h ↦ h.imp_right fun ⟨p, σd, d1, d2, d3, d4, d5, d6⟩ ↦ ⟨p, σd, d1, d2, fun _ ↦ d3, d4, d5, d6⟩⟩

#guard_axioms p09_frozen
#guard_axioms p10_frozen

end ProverAsm.Wave0.Build.Frozen
