import ProverAsm.Contract.Prove.ReturnsWarm
import ProverAsm.Model.End.Repr
import ProverX64V3Clmul.Shim.Start.Main
import ProverX64V3Clmul.Execute.ExecOnce.CallPre
import ProverX64V3Clmul.Execute.ExecOnce.CallModel
import ProverX64V3Clmul.Execute.ExecOnce.CallReads
import ProverX64V3Clmul.Execute.ExecOnce.Image
import ProverX64V3Clmul.Execute.ExecOnce.PoolEnv
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf
import ProverX64V3Clmul.Execute.SegRun.Top.FinOf
import ProverX64V3Clmul.Execute.SegRun.Top.ColdNext
import ProverX64V3Clmul.Execute.WalkMem.WalkIn
import ProverX64V3Clmul.Execute.ExtraPlaced
import Bridge.ProverAsm.Statement.Runtime
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanShim
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure03
import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew
import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss
import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunShim
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentLink
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentOver
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentSpread
import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellHashMap
import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
import Bridge.ProverX64V3Clmul.Code.Isa.ProgramGPow
import Bridge.ProverX64V3Clmul.Code.Isa.RandomRandomState
import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure02
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveIsa
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure02
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec
import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
import Bridge.ProverX64V3Clmul.Code.Execute.MemLink
import Bridge.ProverX64V3Clmul.Code.Execute.MemConflict
import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowGPow
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsEventGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsFixupGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsOverClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeHint
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStringOf
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellVec
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew
import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
import Bridge.ProverX64V3Clmul.Code.Execute.KeccakKeccakInput
import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread
import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
import Bridge.ProverX64V3Clmul.Code.Execute.TraceSrowGrowOne
import Bridge.ProverX64V3Clmul.Code.Isa.ConvertsFromUtf8
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintClosure0
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintInsert
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne2
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow2
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure0
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure05
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKFromIter
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKVec2
import Bridge.ProverX64V3Clmul.Code.Isa.HashKeccakHash
import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecErrorResult2
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02
import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert
import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64GrowOne
import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtU32
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtUsize
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
import Bridge.ProverX64V3Clmul.Code.Runtime.FormatInner
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveAlloc
import Bridge.ProverX64V3Clmul.Code.Runtime.StringWriteStr
import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
import Bridge.ProverX64V3Clmul.Code.Runtime.EnvVarInner
import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0
import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier

/-!
Wave 0 execution targets for the v14 `x86v3clmul` assembly pin, against the
proof-side interfaces in `eb503720c4897d7c43a75ccde9d79b9d0f2e727f`.
These are propositions to prove, not new trusted contracts. All directive indices
below are relative to the indicated placed function on the same Kraken `Host`.
`AtAllocFailure` and `ColdStop` are existing cut predicates, not receipts for a
justified environmental stop. No stop branch supplies a success projection.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input SliceAt AtAllocFailure OutputWritten)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (Plan Mem Run WalkState ExecError maxCells planNew walk)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver mergeAll reach prep Walk
  segmentCount parLo LinksBy SizesBy)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

/-- The serial `Held` instance's concrete graph: per-table row order and exact pre-increment
counts via `stepRows`, and all 25 words of each Keccak input, not just the length of its vector.
This is the `RowsHeld` graph from lane B's `ExecOnce.RowsHeld`. `LanesAppended` does not enforce
an `isize` capacity bound; derive it at consumers from the live block's `LiveMapped`. -/
def EventsAt (d : DataMem) (rows lanes : BitVec 64) (es : List Emit) (ks : Array KeccakState)
    (blocks : List Region) : Prop :=
  ∃ (rh : List WalkMem.RowsHdr) (hk : VecHdr),
    blocks = WalkMem.rowSetBlocks rh ++ hk.block WalkMem.lanesBytes ∧
    (rh.length = 6 ∧ ∀ j < 6,
      let rs := WalkMem.stepRows j [] es
      let h := WalkMem.tableHdr rh j
      WalkMem.RowsAt d (rows + BitVec.ofNat 64 (32 * j)) h rs.length ∧
      ∀ i fs, rs[i]? = some fs → ∀ f ∈ fs,
        WordAt d (WalkMem.rowAddr h (WalkMem.rowBytes.getD j 0) i + BitVec.ofNat 64 f.1)
          f.2.1 f.2.2) ∧
    VecHdrAt d lanes hk ks.size ∧
    ∀ j (hj : j < ks.size) i (_ : i < 25),
      WordAt d (hk.ptr + BitVec.ofNat 64 (WalkMem.lanesBytes * j + 8 * i)) 8 ks[j][i].toNat

/-- The decoded witness and the *memory iteration order* of the actual hint map determine
`Plan::new`. The serial seed is the effect of `Mem::ensure` and the two writes followed by
`Run::new`; the supplied initial Keccak prefix is empty for the early entries. -/
def planOf (p : ProverAsm.Model.Shim.Program) : Plan :=
  (planNew (p.decoded.compiled p.decoded.hints) p.decoded.witness).1

def seedOf (p : ProverAsm.Model.Shim.Program) : WalkState GPow :=
  let f := p.decoded.mainFrame
  (ExecOnce.pubMem (max (p.decoded.prog.length + 2) f) (max f 2)
      p.decoded.publicInput.1 p.decoded.publicInput.2,
    (⟨0, 0, f, 0, (planOf p).streams, fun _ ↦ 0⟩, #[]))

/-- Pin the Rust arguments the real `execute_once` passes at either interpreter call. Source:
`Call1229.SegIn` and `Walks8.call_c1241_0`. Callee entry RSP is the caller frame base, which
includes the pushed return address. -/
def SeedCall (c : ExecOnce.Call) (m : MachineData) : Prop :=
  rspOf m = c.fr.base ∧ reg m .rdi = c.fr.base + 216#64 ∧
  reg m .rsi = c.fr.base + 600#64 ∧ reg m .rdx = c.fr.base + 1496#64 ∧
  reg m .rcx = c.fr.base + 808#64 ∧ reg m .r8 = c.vec

/-- The common compiled formatting path below `ExecError::new`. The libc calls remain
under `RuntimeContracts`; these are the pinned internal bodies, not new external contracts. -/
def errorFormatCode : List (List Directive) :=
  [Runtime.FormatInner.code, Runtime.FmtWrite.code, Runtime.StringWriteStr.code,
   Runtime.ReserveAlloc.code, Runtime.FmtPad.code, Runtime.FmtPadIntegral.code,
   Runtime.FmtWritePrefix.code, Runtime.FmtStrVerifier.code, Runtime.FmtStrCore.code,
   Runtime.FmtString.code, Runtime.FmtUsize.code, Runtime.FmtU32.code]

def mergeCode : List (List Directive) :=
  [MemGrow.code, MemLink.code, MemConflict.code, MemSpread.code, MemClosure20.code,
   ExecuteCellClosure0.code, ExecuteCellGrowOne.code, ExecuteCellHashMap.code, ExecuteCellVec.code,
   ExecErrorNew.code, PredictionArgs.code, ExecuteRunVec2.code, SegmentsSegmentSegment.code,
   TraceRowSetRowSet.code, ExecuteFoldClosure02.code, Isa.RustcRustAlloc.code,
   Isa.RawVecInnerFinishGrow.code, Runtime.ReserveCore.code, Runtime.FinishGrowCore.code,
   Std.RawVecGrowOne7.code, Std.AllocGlobal.code, ExecuteExecErrorResult2.code] ++ errorFormatCode

def walkCode : List (List Directive) :=
  mergeCode ++ [GPowFind.code, GPowLogMiss.code, GPowExtend.code, HintsBoundedDlog.code,
    HintsGPowGPow.code, HintsGPowClosure0.code, Isa.OnceCall.code, StreamPop.code,
    KeccakKeccakInput.code, KeccakPlaceValue.code, TraceDrowGrowOne.code,
    TraceKrowGrowOne.code, TraceKrowPushMut.code, TraceSrowGrowOne.code,
    ExecuteMem2.code, ExecuteWalkNext.code, IndexInsert.code, IndexNew.code,
    HintsGPowClosure02.code, Std.RawVecGrowOne2.code, Std.RawVecInnerFinishGrow.code,
    Field.Gf264F64GrowOne.code, Field.F64Inv.code, Field.Gf264Frobenius.code]

def dispatchCode : List (List Directive) :=
  [Pool.ParallelDrain.code, Pool.ParallelPoolClosure0.code, Pool.ParallelPoolClosure02.code,
   Pool.TopologyTopologyClosure0.code, Pool.TopologyTopologyClosure02.code]

def workerCode : List (List Directive) :=
  walkCode ++ dispatchCode ++ [ExecuteMem.code, SegmentsSegment.code, ExecuteRunClosure0.code, ExecuteRunShim.code,
    PredictionOwn.code, GPowNew.code, SegmentLink.code, SegmentOver.code, SegmentSpread.code,
    SegmentsEventGrowOne.code, SegmentsFixupGrowOne.code, SegmentsOverClosure0.code]

/-- Before the interpreter handoff: planning, trace/vector growth, `DBG_PROF` env lookup,
and the cold TOPOLOGY path. Require these bodies even if the inventory argument is smaller
than the deployed checker's census. -/
def seedCode : List (List Directive) :=
  dispatchCode ++ [ExecutePlanClosure0.code, ExecutePlanNext.code, ExecutePlanShim.code, ExecuteFoldClosure03.code,
   GPowNew.code, GPowExtend.code, MemGrow.code, ExecErrorNew.code, ExecuteRunVec.code,
   TraceRowSetRowSet.code, Runtime.ReserveCore.code, Runtime.FinishGrowCore.code,
   ExecuteFoldClosure0.code, SegmentsEventGrowOne.code, TraceDrowGrowOne.code, ExecuteCellGrowOne.code,
   IndexNew.code, IndexInsert.code, Runtime.EnvVarInner.code, Runtime.Getenv0.code, Runtime.GrowOneVerifier.code,
   Isa.OnceCall.code, Isa.ConvertsFromUtf8.code, Isa.RawVecInnerFinishGrow2.code,
   Bus.LeafBlockGrowOne.code, Field.Gf264F64GrowOne.code, Std.AllocGlobal.code,
   Std.RawVecInnerFinishGrow.code] ++ errorFormatCode

def startCode : List (List Directive) :=
  [Prove.LeanvmProverPinDecodeHint.code, Prove.LeanvmProverPinDecodeOp.code,
   Prove.LeanvmProverPinStringOf.code, Isa.ProgramNew.code, Isa.ProgramGPow.code, Isa.OnceCall.code,
   Isa.RandomRandomState.code, Isa.LinuxHashmapRandomKeys.code, Isa.ConvertsFromUtf8.code,
   Isa.IsaRHintClosure0.code, Isa.IsaRHintInsert.code, Isa.RawVecGrowOne.code,
   Isa.RawVecInnerFinishGrow.code, Isa.RustcRustAlloc.code, Runtime.ReserveIsa.code,
   Isa.RawVecGrowOne2.code, Isa.RawVecInnerFinishGrow2.code, Isa.HashKeccakHash.code,
   Isa.FieldKClosure0.code, Isa.FieldKClosure05.code, Isa.FieldKFromIter.code,
   Isa.FieldKVec2.code, Verifier.FieldClmul.code]

/-- The P.02/P.03 cross-overlay handoff: all bodies from the checker inventory are
placed, not a selected closure. The integration site must instantiate `fns` with
P.02's exact `proverX64ElfSpec.codeFns` and transfer the corresponding P.03
placements to this same host. `localBodies` identifies the already-audited b9b
bodies by exact directive-list membership, not just label equality. The e584
checker inventory is not importable here; this interface does not assert that
the cross-overlay body identities or the linked placements have been proved.
`Placed` checks first-occurrence labels; `FileAt` alone describes data, not code. -/
def PinnedCalleePlacement [Host] (fns : List (Kraken.Label × List Directive))
    (localBodies : List (List Directive)) : Prop :=
  localBodies ⊆ fns.map Prod.snd ∧ ∀ f ∈ fns, ∃ k, Placed f.2 k

/-- Existing D16 regular-return entropy contract on the resolved `hashmap_random_keys` leaf.
Its two result words are unconstrained. This does not authorize a generic panic or writes to
`OS_FUNCTIONS` on the fallback; that site and D14 E-c provenance remain separate obligations. -/
def StartEntropy [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! Isa.LinuxHashmapRandomKeys.entryLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ RandomInit S σ m)
    (fun m m' ↦ ∃ σ', RtPost rt S σ σ' (InRegions getrandomStatics) m m' ∧ m'.df = false)

/-- Writable statics of `start`'s callees, from `Shim.Start.Callees` (`RandomState::new`,
`getrandom`) and the named writable regions in `EntryImage.returnStatics`. -/
def StartWrites [Kraken.Labels] (tls : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (tls + addrOf keysDtpoffLabel) 24 q ∨
  InRange (addrOf hrkDevice) 8 q ∨ InRange (addrOf hrkOsFunctions) 8 q ∨
  InRange (addrOf hrkAvail) 1 q ∨ InRange (addrOf hrkInsecure) 1 q ∨
  InRange (addrOf gPowTablesLabel) 56 q

/-- The program's `isa::g_pow` tables have been published: the mapped `Once` word is
`COMPLETE` and both initialized power buffers are live. This is not the executor's
`bounded_dlog` `TABLE`, and it does not say the pool has been started. -/
def IsaTablesReady [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  GPowTablesAt σ d ∧ WordAt d (addrOf gPowTablesLabel + 48#64) 4 0

/-- Preserve the same tables: the entire header and both buffers keep their bytes,
and the returned runtime still has the initialized tables live. -/
def IsaTablesKept [Kraken.Labels] (σ' : RtState) (d d' : DataMem) : Prop :=
  IsaTablesReady σ' d' ∧
    ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d) q →
      d'.get? q = d.get? q

/-- The concrete `Shim.StartPostM` with its successful branch strengthened on the
*same* returned runtime. `ProgramNew.ProgramNewPost` supplies both TABLES facts
on `Program::new` success, since each opcode encoding calls `g_pow` on a nonempty
successful program (`isa/src/program.rs`). A decoder or program refusal supplies
no such receipt. The `start` epilogue must preserve the callee's initialized tables. -/
def StartPostTables [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (x : Input) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  let outp := reg m .rdx
  ∃ σ', Shim.RtPostW rt S σ σ'
      (fun q ↦ InRange res 296 q ∨ InRange (outp + 16#64) 16 q ∨ StartWrites (σ.tls 0) q) m m' ∧
    m'.df = false ∧ OutputWritten m'.dmem outp 0 0 ∧
    ProverAsm.Model.End.StartPost shimRepr x outp res σ m σ' m'.dmem ∧
    (ProverAsm.Model.End.fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 → IsaTablesReady σ' m'.dmem)

/-- Existing `ColdNext.seg_cold` footprint for setup and `IN_TASK`. -/
def ColdSetupWrites [Kraken.Labels] (tls : BitVec 64) (threads : Nat) (q : BitVec 64) : Prop :=
  PoolWrites tls threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q

/-- The existing pool's caller-owned frame (`ReturnsWarm.ReturnW`) and the cold setup
footprint. Newly handed worker memory is accounted for separately by the runtime. -/
def DispatchWrites [Kraken.Labels] (c : ExecOnce.Call)
    (pool : ProverAsm.Contract.Prove.EntryImage.PoolSt) (T : Nat) (q : BitVec 64) : Prop :=
  ProverAsm.Contract.Prove.EntryImage.ReturnW c.σ (c.σ.tls 0) pool c.m0.dmem q ∨
  ColdSetupWrites (c.σ.tls 0) T q

/-- The environment received from `execute_once`. Keep its actual write set and TOPOLOGY
read set; a predicate chosen by the consumer (e.g. the empty write set) is insufficient. -/
def SeedDispatchEnv [Kraken.Labels] (c : SegRun.Top.Ctx) : Prop :=
  ∃ (src : ExecOnce.Call) (pool : ProverAsm.Contract.Prove.EntryImage.PoolSt),
    SeedCall src c.m0 ∧ c.rt = src.rt ∧ c.σ0.tls 0 = src.σ.tls 0 ∧
    c.E = ExecOnce.topoEnv (DispatchWrites src pool c.threads)

/-- The ABI allocation-failure entries that really abort. In particular, `raw_vec::handle_error`
with `RDI = 0` is a capacity-overflow panic, not an allocation abort. -/
def AllocationAbort [Kraken.Labels] (st : MachineState) : Prop :=
  AtAllocFailure st ∧ AbortStop st

/-- P.06 (execution seed). `start` decodes the ABI input and constructs `isa::Program` into
`shimRepr`, including its stacked bytecode. From the returned program, witness and public input
as passed by the caller, run placed `execute_once` to the *callee entry* of `segments::run`
(call 1229, return 1230) or the no-profile `walk::<Mem>` (return 1250). Supply the concrete
`Plan::new` and both consumers' initial states, including `InsMatch` to the input's actual ISA
program. Sources: `rustc_prover/shim`, `cpu/execute.rs::{Plan::new,execute_once}`,
`ExecOnce.CallPre`, `ExecOnce.CallModel`, `Walks8`, `Shim.Start.Main`.
`StartProgram`, the argument representation, and the live initialized `TABLES` are the caller's
handoff from the first conjunct, not substitutes for `start`'s machine execution. The seed
returns the same `TABLES` header and buffers under the interpreter's runtime. The other entry
facts are the P.04 ABI/heap and
accepted-argument scope (no frame refusal or duplicate streams; numeric hints in their source
ranges); `EnvLookupP` is the approved `DBG_PROF` deployment contract. The P.05 topology and pool
frame are obtained from the input's pool state, not an execution post. The target must exhibit
`HeldLaws` for `EventsAt`; `rowsHeld`'s move and append laws (with no capacity bound in `Held`)
supply it. `DfKept` is a proof obligation about the deployed machine, not an extra libc
contract. If the linked host only gives direction-flag preservation on the scoped steps,
the consumers of the global `DfKept` must be restricted to those steps.
`RuntimeContracts` is the existing approved bundle; D16's regular-return entropy
supplier is named separately. Entry live/read-only/GOT/stack facts belong to
the P.03–04 caller (`ExecuteOncePre`, `CallReads`), not to the plan's output.
The stack must allow the interpreter's longest scoped libc-call chain. -/
def executionSeed [Host] (fns : List (Kraken.Label × List Directive))
    (rt : Runtime) (startStack libcStack workerStack : Nat)
    (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off → StartEntropy rt libcStack →
  PinnedCalleePlacement fns (startCode ++ seedCode) → DfKept →
  libcStack + 4176 + 544 + Shim.Start.fsz ≤ startStack →
  (∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k →
    Kraken.label! Shim.startLabel = Host.addrOf k →
    ∀ σ x R buf cap, Shim.SpecOrAlloc (Host.addrOf k)
      (fun m ↦ σ.tls 0 = tls ∧ StackOffLive σ
        (rspOf m - BitVec.ofNat 64 startStack) (startStack + 8) ∧
        Shim.StartPre rt startStack (StartWrites tls) σ x R buf cap m)
      (StartPostTables rt startStack σ x)) ∧
  ∃ H : WalkMem.HeldLaws, H.Held = EventsAt ∧
  ∀ (x : Input) (p : ProverAsm.Model.Shim.Program) (c : ExecOnce.Call) (seg : Bool)
    (k ke ks : Nat) (pb : List Region) (tb : Option GPowHdr)
    (pool : ProverAsm.Contract.Prove.EntryImage.PoolSt),
    c.rt = rt → c.σ.tls 0 = tls →
    libcStack + 3344 + ExecOnce.segRunFrame ≤ c.S →
    Placed ExecuteExecuteOnce.code k → Placed ExecuteMem.code ke →
    Placed SegmentsRun.code ks → ExecOnce.Entry c → ExecOnce.SegArg c seg → ExecOnce.EnvLookupP c →
    ExecOnce.EntryLive c → ExecOnce.EntryReads c [] → ExecOnce.EntryRo c →
    ExecOnce.LoopRo c → ExecOnce.SegRunImage c.m0.dmem →
    HoleUnmapped c.m0.dmem → ProverX64V3Clmul.Hints.DlogTableAt c.σ c.m0.dmem tb →
    StackOffLive c.σ (rspOf c.m0 - BitVec.ofNat 64 (c.S + ExecOnce.frameSize))
      (c.S + ExecOnce.frameSize + 8) →
    Shim.StartProgram x p → IsaTablesReady c.σ c.m0.dmem →
    c.mf = p.decoded.mainFrame → c.mf < maxCells →
    c.names = p.decoded.witness.map Prod.fst → c.names.Nodup →
    shimRepr.programAt c.m0.dmem c.prog p pb →
    SliceAt 48 8 shimRepr.witnessElem c.m0.dmem c.wit.toNat p.decoded.witness →
    ProverAsm.Model.End.LanesAt c.m0.dmem c.pub p.decoded.publicInput.1 →
    ProverAsm.Model.End.LanesAt c.m0.dmem (c.pub + 24#64) p.decoded.publicInput.2 →
    VecHdrAt c.m0.dmem c.vec ⟨0, 8⟩ 0 →
    (∀ e ∈ p.decoded.hints, ∀ h ∈ e.2,
      ProverAsm.Model.Execute.hintWF h ∧ h.isPrint = false) →
    pool.At c.σ (c.σ.tls 0) cell off c.m0.dmem →
    let plan := planOf p
    let seed := seedOf p
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      SeedCall c st.data ∧ NoWrap (reg st.data .rsi) 48 ∧ WalkMem.InsMatch plan x.prog ∧
      ∃ planBuffers,
        let K := WalkMem.fixedKit (ExecOnce.eoReads c planBuffers) H
        if seg then
          st.pc = Host.addrOf ks ∧ retOf st.data = Host.addrOf (k + 1230) ∧
          ∃ σ S T bl tb, S + ExecOnce.segRunFrame = c.S ∧
            IsaTablesKept σ c.m0.dmem st.data.dmem ∧
            (∀ b ∈ planBuffers, b ∈ σ.live ∧ b ∉ bl) ∧
            ExecOnce.SegRunPre K (ExecOnce.topoEnv (DispatchWrites c pool T))
              rt S σ plan x.prog T seed [] bl tb st.data
        else
          st.pc = Host.addrOf ke ∧ retOf st.data = Host.addrOf (k + 1250) ∧
          reg st.data .r9 = c.fr.base + 88#64 ∧ ∃ σ S bl tb,
            S + WalkMem.walkFrame = c.S ∧ IsaTablesKept σ c.m0.dmem st.data.dmem ∧
            (∀ b ∈ planBuffers, b ∈ σ.live ∧ b ∉ bl) ∧
            WalkMem.WalkMemPre K rt S σ plan x.prog seed [] .never bl tb st.data)
      ⟨c.m0, Host.addrOf k⟩

/-- The exact successful job tokens: each populated 584-byte slot holds the corresponding model
segment (including its stream cursors, overlay, private results and ordered lanes). The full
`AtRan` in the target supplies ownership, typed rows and fixup bindings in those same slots. -/
def JoinedSlots (ob : BitVec 64) (gs : List SegOut) (d : DataMem) : Prop :=
  ∀ i g, gs[i]? = some g → SegRun.SlotAt d (SegRun.slot ob i) (some g)

/-- Worker capture layout at 2006 (`segments.rs::dispatch`, directives 1960–2005;
`Top.Prep.Launch`, `WorkerEnvAt`). Every address is the actual caller's frame or argument. -/
def launchEnv [Kraken.Labels] (c : SegRun.Top.Ctx) (ob bp : BitVec 64) : SegRun.WorkerEnv where
  env := c.R + 448#64
  mc := c.R + 1704#64
  op := c.R + 704#64
  base := ob
  dc := c.R + 1024#64
  bp := bp
  pr := c.R + 328#64
  pv := c.R + 776#64
  plo := c.R + 768#64
  ga := c.R + 1744#64
  sv := c.ra
  cv := c.ra + 24#64
  pl := c.pl

/-- PROPOSED. Facts of the linked image that the list `workerCode` and the C library's contracts do not state:
`segments::run`'s constant pools are aligned for `vmovdqa` (E39), `TOPOLOGY` does not wrap, and the inventory has
the bodies that `workerCode` does not name (E40, E42, E47). Producer: P.03 and the checker's inventory. -/
structure ImageBounds [Kraken.Labels] (fns : List (Kraken.Label × List Directive)) : Prop where
  roAlign : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0
  topoWrap : NoWrap (addrOf topologyLabel) 20
  extra : extraCode ⊆ fns.map Prod.snd

/-- PROPOSED. Facts of a call of `segments::run` that `SegRunPre` does not state: the lists of the first state are
within its steps (E31, E33), the number of threads is a 64-bit number (E55), `TOPOLOGY` is off `TABLE` (E56), and the
plan's first word is off `TABLE` and off what the call writes (E57). Producers: `SizesBy.of_seed`, `pool_of_call`. -/
structure CallBounds [Kraken.Labels] (c : SegRun.Top.Ctx) : Prop where
  sizes : SizesBy c.x0
  threads : c.threads < 2 ^ 64
  topoOff : ∀ q, c.E.reads c.m0 q → ¬ ProverX64V3Clmul.Hints.TableMem c.tb0 q
  planOff : ∀ q, InRange c.pl 8 q →
    ¬ ProverX64V3Clmul.Hints.TableMem c.tb0 q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q

/-- PROPOSED. What the loop's head (44) has besides `Base` and the objects (E38): no block of the function's own, the
lists within the steps, the frame's words, and the function's precondition for the state there. Producers:
`Serial.segRun_head` for the first pass, `Serial.drops_head` for each later one. -/
structure HeadBounds [Host] (c : SegRun.Top.Ctx) (s : WalkState GPow) (es : List Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) : Prop where
  own : own = []
  sizes : SizesBy s
  slots : HeadSlots c (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) d
  pre : ExecOnce.SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads s (c.es0 ++ es) bl tb (c.virt d)

/-- P.06 launch packet for the worker's page copy, prediction, environment and remaining
live/readonly facts from `Prep.ready_toLaunch`. Ownership is before any claim runs. -/
def CapturesAt [Host] (c : SegRun.Top.Ctx) (yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (ob : BitVec 64) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) : Prop :=
  let d := st.data.dmem
  let L := segmentCount n c.threads
  let bs := Pass.bs n c.threads
  (∃ it, HeadSlots c it d ∧ it = σ.tls 0 + addrOf inTaskDtpoffLabel) ∧
  reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * L) ∧
  WordAt d (c.R + 72#64) 8 L ∧
  RunEnv c σ tb d ∧ ArgsEnv c σ d ∧
  (∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2) ∧
  (∃ bp : BitVec 64,
    WordAt d (c.R + 112#64) 8 bp.toNat ∧ SegRun.WorkerEnvAt d (launchEnv c ob bp) bs.length ∧
    ∀ j < bs.length, WordAt d (bp + BitVec.ofNat 64 (8 * j)) 8 (bs.getD j 0)) ∧
  (∃ hc hd ha, SegRun.PredAt d (c.R + 328#64) hc hd p ∧
    SegRun.ArgsAt d (c.R + 384#64) ha p.args) ∧
  SegRun.ParLoAt d (c.R + 768#64) (parLo p bs) ∧
  (∃ (h : Hdrs) (buf : List Region),
    h.ob = ob ∧ h.cap = L ∧ OwnHeld c yp own (fun _ ↦ False) h buf d) ∧
  ∃ (h cp : VecHdr) (pg : Nat → BitVec 64), ∃ ctrl ht,
    SegRun.MemAt d c.ma h pg ctrl ht yp.1 ∧
    VecHdrAt d (c.R + 776#64) cp yp.1.pages ∧
    (∀ b ∈ cp.block 8, b ∈ own ∧ b ≠ (ob, SegRun.outBytes * L)) ∧
    ∀ i < yp.1.pages,
      WordAt d (cp.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat ∧
      (pg i, WalkMem.pageBytes) ∈ bl

/-- P.06's ready dispatch frame, produced by `segments::run`'s serial `FIRST` walk, iteration
1/2 measurements, qualification, predicted-start probes through iteration `FIRST`, and
`unseen_is_empty` (`Top.Serial.Prep`); then reservation, g-power-table handoff and result
allocation (`Top.Prep.Go`, `Launch.Keep`). No published output is a premise of this cut. -/
def LaunchSeed [Host] (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (ob : BitVec 64) (st : MachineState) : Prop :=
  Base c 2006 σ (bl ++ own) tb st ∧
  (∃ y, Pass c s t p n y ∧ yp = (execDriver c.plan).prepare y (reach p n)) ∧
  PassE c p n yp es ∧ Prep.CountsBy s ∧
  MergeKeep c yp p n ob bl own σ tb st.data.dmem ∧
  ObjsHeld c σ tb st.data.dmem yp (c.es0 ++ es) bl ∧
  CapturesAt c yp p n ob bl own σ tb st

/-- Cold setup's relational cut at 2028 (`ColdWalk.cold_setup`, `ColdNext.seg_cold`).
The actual state at that cut supplies the setup witness. Undefined flags need not agree
between paths. The rebase changes only the thread/live view of the same call. -/
def ColdSetupAt [Host] (c : SegRun.Top.Ctx) (σ σ1 : RtState) (pn : List Region)
    (start warm : MachineState) : Prop :=
  (∃ lv tb0, Sofar c σ lv tb0 start.data.dmem) ∧
  c.At 2028 warm ∧ (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧
    SetupStep c (ColdSetupWrites (σ.tls 0) c.threads) σ start.data.dmem σ1 warm.data.dmem

/-- A running claim must keep the whole caller read set, including the kit's shared
objects, and the sixteen bytes of the empty link hash group. The pool's `ro`
field alone only protects `segRunRoRegions`. -/
def ClaimReadsHeld [Kraken.Labels] (c : SegRun.Top.Ctx) (d : DataMem)
    (ro group : BitVec 64 → Prop) : Prop :=
  (∀ q, RoByte c q → ro q) ∧
  ∀ (ctrl : BitVec 64), WordAt d (c.ma + 696#64) 8 ctrl.toNat →
    WordAt d (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q → group q

/-- The existing pool's dispatch effects which `Sofar.same` must allow. Runtime-owned
allocations and fresh blocks have their own frame; these are the old pool's actual effects. -/
def WarmDispatchFrame [Kraken.Labels] (c : SegRun.Top.Ctx) (P : PoolPlace) (σ : RtState)
    (l : Nat → BitVec 64 × Nat) (d : DataMem) : Prop :=
  ∀ q, InRange (site c P σ l d).it 1 q ∨
    PoolMem P.p P.wp c.threads d q ∨ (2 ≤ c.threads ∧ LateMem σ c.threads P.tbs q) ∨
    InRegions (ProverAsm.Statement.Commit.X64.Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q →
    c.E.writes c.m0 q

/-- PROPOSED. An entry of a failed allocation, whatever RDI is, or the runtime's named unwind stop. So this accepts one
panic, the capacity overflow (`raw_vec::handle_error` with `RDI = 0`; E26, E53), and, unlike `AtStop`, no other one. -/
def ClaimStop [Kraken.Labels] (st : MachineState) : Prop :=
  AtAllocFailure st ∨ st.pc = Kraken.label! resumeUnwindLabel

/-- The exact P.06→P.07 receipt. The model slots start at the pointer that the merge
actually reads (`LaunchSeed.MergeKeep.outVec` is kept by dispatch). The returned pool
site is a witness at this same join, not just a conditional budget on any site. -/
def JoinedEvents [Host] (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (ob : BitVec 64) (gs : List SegOut) (st : MachineState) : Prop :=
  Merge.AtRan c s t yp p n es bl own σ tb st ∧
    (∃ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem) ∧
    WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat ∧
    (∃ pg obl, RanSegs c yp p n ob pg obl own st.data.dmem) ∧
    JoinedSlots ob gs st.data.dmem

/-- Each allocating claim has its worker and interpreter frames, `bounded_dlog`'s slow path,
and the approved libc budget. `drain`'s larger step contract is available only up to `Sw`;
its frame and the enclosing dispatch stack are accounted for separately. -/
def ClaimRoom (libcStack Sw Sd S : Nat) : Prop :=
  libcStack + 3168 + 160 + 2800 + SegRun.workerFrame ≤ Sd ∧ Sd ≤ Sw ∧
    Sd + drainFrame + 232 ≤ S

/-- P.06 (completed events). Discharge the successful serial `walk::<Mem>` against its real
placement and exact postcondition (`Never`, `First`, `At`). The serial probe clause produces the
ready dispatch frame rather than assuming its `Pass` or captures at interpreter entry.
At `map_collect` (2006→2131), prove the worker *per claim* under the approved machine drain's
read/write and allocation conditions, then supply `AtRan` and the exact `RunSegs` outputs.
The sequential `WorkerSpec` alone is not a supplier for that concurrent contract.
The cold and retained/inline arms state separate P.05 caller receipts, with `ClaimRoom`
binding the selected stack to the same TLS/worker contract. A cold setup is not already ready.
P.03 supplies `Wave0.Host.ExecutePlaceValueAligned 0`, spelled out below so the
overlays need not import one another. `PlaceValue.placeValue_of_align` consumes
exactly this fact; compose it with `PlaceValue.seq_holed` and the same `S - 192`
stack calculation as `PlaceValue.placeValue_holed`, without needing its `LinkOk`
wrapper. Merely loading the correct table bytes does not establish the alignment.
P.03 likewise supplies `Wave0.Host.ExecuteTableAligned 0` for the aligned atomic
access to the `TABLE` Once word. P.05 supplies the pool frame and its separation
from the full claim reads; in a cold process `Plain` is preserved across setup.
`SeedDispatchEnv` ties both parallel clauses to the write set output by `executionSeed`;
only the named allocation and unwind stops discharge a dispatch.
Sources: `cpu/execute.rs::walk`, `cpu/segments.rs::{run,dispatch}`, `WalkMem.Contract`,
`SegRun.Worker.Contract`, `Pool.SegRun.Dispatch`, `Merge.FirstHalf.AtRan`. -/
def completedEvents [Host] (fns : List (Kraken.Label × List Directive))
    (rt : Runtime) (libcStack workerStack : Nat)
    (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  (addrOf ".LCPI195_0").toNat % 32 = 0 →
  (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat % 8 = 0 →
  ImageBounds fns → PinnedCalleePlacement fns workerCode → DfKept →
  (∀ (K : WalkMem.MemWalkKit) (S k : Nat),
    K.Held = EventsAt → libcStack + 3344 ≤ S → Placed ExecuteMem.code k →
    ∀ σ plan prog (x : WalkState GPow) es stop bl tb b m r ks,
      walk plan stop x.2.2 x.1 x.2.1 = (.ok (b, m, r, ks) : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) →
      WalkMem.WalkIn stop x → ∀ entry, WalkMem.WalkMemPre K rt S σ plan prog x es stop bl tb entry →
        Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
          st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧
          WalkMem.WalkMemPost K rt S σ plan prog x es stop bl entry st.data)
          ⟨entry, Host.addrOf k⟩) ∧
  (∀ (c : SegRun.Top.Ctx) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState),
    c.rt = rt → c.σ0.tls 0 = tls → libcStack + 3344 ≤ c.S → Placed SegmentsRun.code c.k →
    NoWrap c.pl 48 → SeedDispatchEnv c → (∀ q, c.KSreads q → c.K.reads q) →
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 → CallBounds c →
    (s = c.x0 ∧ c.x0.2.1.steps = 0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨
      ∃ es bl own σ tb, Base c 44 σ (bl ++ own) tb entry ∧ Prep.CountsBy s ∧
        Cont c s ∧ ContE c s es ∧
        GoOk c s (c.es0 ++ es) ∧ WalkMem.ObjsAt c.K entry.data.dmem c.ma c.ra c.la s
          (c.es0 ++ es) bl ∧ HeadBounds c s es bl own σ tb entry.data.dmem) →
    Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) →
    prep (execDriver c.plan) c.threads t (.ready p n v) →
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n))
        p n es bl own σ tb ob st) entry) ∧
  (∀ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut),
    c.rt = rt → σ.tls 0 = tls → libcStack + 3344 ≤ c.S →
    Placed SegmentsRun.code c.k → Placed ExecuteRunClosure0.code kw →
    Kraken.label! ExecuteRunClosure0.entryLabel = Host.addrOf kw →
    NoWrap c.pl 48 → SeedDispatchEnv c → (∀ q, c.KSreads q → c.K.reads q) →
    ExecOnce.SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    LaunchSeed c s t yp p n es bl own σ tb ob st →
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    (let joined := fun (c' : SegRun.Top.Ctx) (st' : MachineState) ↦ ClaimStop st' ∨
       ∃ bl' own' σ' tb', JoinedEvents c' s t yp p n es bl' own' σ' tb' ob gs st'
     (∀ P l, PoolSite c P σ l tb (bl ++ own) st.data.dmem →
       P.tbs 0 = tls → P.cell = cell → P.off = off →
       WarmDispatchFrame c P σ l st.data.dmem →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
       ClaimReadsHeld c st.data.dmem (QuietRo (site c P σ l st.data.dmem))
         (site c P σ l st.data.dmem).Still →
       ClaimRoom libcStack workerStack P.Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (joined c) st) ∧
     (∀ I line Sd, ColdSite I c σ tls off line st.data.dmem →
       ColdHeld c σ tls line tb (bl ++ own) st.data.dmem →
       ClaimReadsHeld c st.data.dmem (Plain c σ tls line st.data.dmem)
         (Plain c σ tls line st.data.dmem) →
       WordAt st.data.dmem (tls + addrOf inTaskDtpoffLabel) 1 0 →
       (∀ q, ColdSetupWrites tls c.threads q →
         c.E.writes c.m0 q ∧ ¬ ProverX64V3Clmul.Hints.TableMem tb q ∧
         ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q) →
       (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q) →
       ClaimRoom libcStack workerStack Sd (c.S + WalkMem.walkFrame) →
       Eventually (step1 Host.exe) (fun warm ↦ ColdStop warm ∨
         ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧
           Eventually (step1 Host.exe) (joined (c.rebase σ1 pn)) warm) st)))

/-- P.07 (nonempty finish frame), consumed by C6.02. Starting from the actual joined segments
at 2131, collect the live `Some` outputs and run worker-end/held-frame checks and ordered merge
through `.LBB485_567` (3625). The model's success selects the early route; machine merge success,
`AtFin`, its pool site, `PassOff` and all finish premises are conclusions. The `FinG` and its part
count are read from that same frame. Sources: `cpu/segments.rs::{dispatch,merge,finish}`,
`Merge.FirstHalf.ran_atFin`, `AtFin`, `FinOf.finIn`, `PassPre`, and `SrcPcs`.
`SegRunPre` is P.06's caller receipt and `AtRan` its completed-events receipt; placement and
stack budget belong to P.02–05. In particular `MergeWrites`, `InsMatch`, `PassOff`, `FinPre` and
`SrcPcs` are not extra preconditions. A returning witness must have two successful nonempty
segments (fixture candidate: `segments/tests.rs::plain_loop_runs_as_segments`, `FRAME0`,
`heap = false`, 40 witness entries, `T = 2`, bounds `[5,22,39]`);
the statement quantifies over all accepted partitions, not just this test. -/
def finishFrame [Host] (fns : List (Kraken.Label × List Directive))
    (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (z : StackParts),
    RuntimeContracts c.rt libcStack workerStack tls cell off → libcStack ≤ c.S →
    PinnedCalleePlacement fns mergeCode → DfKept → Placed SegmentsRun.code c.k →
    (∀ q, c.KSreads q → c.K.reads q) →
    (∃ entry : SegRun.Top.Ctx,
      NoWrap entry.pl 48 ∧ SeedDispatchEnv entry ∧
      ExecOnce.SegRunPre entry.K entry.E entry.rt entry.S entry.σ0 entry.plan entry.prog entry.threads
        entry.x0 entry.es0 entry.bl0 entry.tb0 entry.m0 ∧
      (c = entry ∨ ∃ σ0 σ1 pn launch warm, ColdSetupAt entry σ0 σ1 pn launch warm ∧
        c = entry.rebase σ1 pn)) →
    JoinedEvents c s t yp p n es bl own σ tb ob gs st → LinksBy s →
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1)
      0 s' gs = some w →
    (∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem →
      z.Fit (c.S + WalkMem.walkFrame) P.Sd) →
    Eventually (step1 Host.exe) (fun fin ↦ AllocationAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        c.At 3625 fin ∧ AtFin c s t yp p n es bl' own' σ' tb' fin ∧
        AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧
        z.Fit (c.S + WalkMem.walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧
        WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧
        WalkMem.InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧ F.OutsHeap obl ∧
        PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧
        F.RowSetForm fin.data.dmem) st

end Wave0.Execution
