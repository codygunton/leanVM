module

public import ProverX64V3Clmul.Execute.Frozen.P06.Words
public import ProverX64V3Clmul.Execute.ExecOnce.WitnessBlocks
public import ProverX64V3Clmul.Shim.Start.Cuts
public import ProverX64V3Clmul.Shim.StartK.RandomCaller
public import ProverX64V3Clmul.Shim.StartK.SpecOr
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne
public import Bridge.ProverX64V3Clmul.Code.Runtime.EnvVarInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceCodeOf
import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRunElems
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# The frozen `executionSeed`, and what is missing for it (x86-64)

`executionSeed` is the text frozen at `eb503720c4`, word for word. It has two clauses: `start` returns with the program and with `TABLES` built, and `execute_once` comes from its entry to the interpreter's call.

**`frozen_executionSeed_of`** proves it from the landed theorems. Each thing that is not proved is a hypothesis with a name. There are two kinds:

- facts of the linked file, of the stacks and of the C library, as they are: `h_extraBodies`, `h_tablesNotNull`, `h_startStack`, `h_workerStack`, `h_entropy`, `h_getenv`;
- all others are gaps: **the frozen clause itself, for the calls that lack one named fact** (`StartGap`, `SeedGap`). For the calls that have all the facts the clause is proved.

`seedGaps_of_frozen`: the frozen text gives each gap. So no gap asks more than the frozen text, and if one of them is false, then the frozen text is false.

The second clause of the text describes a call of `execute_once` by separate facts. The landed theorem is about a call that a run of `cpu::prove` makes (`OnceRun`). `h_ofRun` is the text for all other calls.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input SliceAt AtAllocFailure OutputWritten ValidInput)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (Plan WalkState maxCells planNew)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

@[expose] public section

/-! ## The frozen definitions that main does not have (`eb503720c4`) -/

/-- **The plan of the program** (frozen text): `Plan::new` on the hint map in its order in memory. -/
def planOf (p : ProverAsm.Model.Shim.Program) : Plan :=
  (planNew (p.decoded.compiled p.decoded.hints) p.decoded.witness).1

/-- **The walk's state at the interpreter's call** (frozen text): the memory with the public input, the run at the start of the main frame, no Keccak step. -/
def seedOf (p : ProverAsm.Model.Shim.Program) : WalkState GPow :=
  let f := p.decoded.mainFrame
  (ExecOnce.pubMem (max (p.decoded.prog.length + 2) f) (max f 2)
      p.decoded.publicInput.1 p.decoded.publicInput.2,
    (⟨0, 0, f, 0, (planOf p).streams, fun _ ↦ 0⟩, #[]))

/-- **The bodies of `execute_once` before the interpreter's call** (frozen text). -/
def seedCode : List (List Directive) :=
  dispatchCode ++ [ExecutePlanClosure0.code, ExecutePlanNext.code, ExecutePlanShim.code, ExecuteFoldClosure03.code,
   GPowNew.code, GPowExtend.code, MemGrow.code, ExecErrorNew.code, ExecuteRunVec.code,
   TraceRowSetRowSet.code, Runtime.ReserveCore.code, Runtime.FinishGrowCore.code,
   ExecuteFoldClosure0.code, SegmentsEventGrowOne.code, TraceDrowGrowOne.code, ExecuteCellGrowOne.code,
   IndexNew.code, IndexInsert.code, Runtime.EnvVarInner.code, Runtime.Getenv0.code, Runtime.GrowOneVerifier.code,
   Isa.OnceCall.code, Isa.ConvertsFromUtf8.code, Isa.RawVecInnerFinishGrow2.code,
   Bus.LeafBlockGrowOne.code, Field.Gf264F64GrowOne.code, Std.AllocGlobal.code,
   Std.RawVecInnerFinishGrow.code] ++ errorFormatCode

/-- **The bodies of `start`** (frozen text). -/
def startCode : List (List Directive) :=
  [Prove.LeanvmProverPinDecodeHint.code, Prove.LeanvmProverPinDecodeOp.code,
   Prove.LeanvmProverPinStringOf.code, Isa.ProgramNew.code, Isa.ProgramGPow.code, Isa.OnceCall.code,
   Isa.RandomRandomState.code, Isa.LinuxHashmapRandomKeys.code, Isa.ConvertsFromUtf8.code,
   Isa.IsaRHintClosure0.code, Isa.IsaRHintInsert.code, Isa.RawVecGrowOne.code,
   Isa.RawVecInnerFinishGrow.code, Isa.RustcRustAlloc.code, Runtime.ReserveIsa.code,
   Isa.RawVecGrowOne2.code, Isa.RawVecInnerFinishGrow2.code, Isa.HashKeccakHash.code,
   Isa.FieldKClosure0.code, Isa.FieldKClosure05.code, Isa.FieldKFromIter.code,
   Isa.FieldKVec2.code, Verifier.FieldClmul.code]

/-- **`hashmap_random_keys` returns** (frozen text): it writes only the three statics of `getrandom`, the memory of the runtime and the stack. -/
def StartEntropy [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! Isa.LinuxHashmapRandomKeys.entryLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ RandomInit S σ m)
    (fun m m' ↦ ∃ σ', RtPost rt S σ σ' (InRegions getrandomStatics) m m' ∧ m'.df = false)

/-- **The statics that `start` writes** (frozen text). -/
def StartWrites [Kraken.Labels] (tls : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (tls + addrOf keysDtpoffLabel) 24 q ∨
  InRange (addrOf hrkDevice) 8 q ∨ InRange (addrOf hrkOsFunctions) 8 q ∨
  InRange (addrOf hrkAvail) 1 q ∨ InRange (addrOf hrkInsecure) 1 q ∨
  InRange (addrOf gPowTablesLabel) 56 q

/-- **`TABLES` of `isa::g_pow` are built and their two buffers are live** (frozen text). -/
def IsaTablesReady [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  GPowTablesAt σ d ∧ WordAt d (addrOf gPowTablesLabel + 48#64) 4 0

/-- **`TABLES` are built, with the bytes that they had** (frozen text). -/
def IsaTablesKept [Kraken.Labels] (σ' : RtState) (d d' : DataMem) : Prop :=
  IsaTablesReady σ' d' ∧
    ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d) q →
      d'.get? q = d.get? q

/-- **`start`'s postcondition, with `TABLES` built after a success** (frozen text). -/
def StartPostTables [Host] (rt : Runtime) (S : Nat) (σ : RtState)
    (x : Input) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  let outp := reg m .rdx
  ∃ σ', Shim.RtPostW rt S σ σ'
      (fun q ↦ InRange res 296 q ∨ InRange (outp + 16#64) 16 q ∨ StartWrites (σ.tls 0) q) m m' ∧
    m'.df = false ∧ OutputWritten m'.dmem outp 0 0 ∧
    ProverAsm.Model.End.StartPost shimRepr x outp res σ m σ' m'.dmem ∧
    (ProverAsm.Model.End.fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 → IsaTablesReady σ' m'.dmem)

/-- **The frozen text** (`eb503720c4`), word for word.
It is a record: its premise `DfKept` is false of a process with glibc, so the text says nothing of one, and nothing may be built on it. -/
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

/-! ## The clauses, with the calls that lack a fact -/

/-- **The bodies that `start` and `execute_once` reach and the frozen lists do not name**: 21 of `start`, and three of `bounded_dlog`'s table. -/
def seedExtraCode : List (List Directive) :=
  [Field.Gf264x3F192PushMut.code, Field.Gf264x3F192PushMut2.code, Field.Gf264x3F192Vec.code,
   Field.Gf264x3F192Vec4.code, Isa.FieldKClosure02.code, Isa.FieldKClosure03.code,
   Isa.FieldKClosure04.code, Isa.IsaCompiledProgramCompiledProgram.code, Isa.IsaRHintHashMap.code,
   Isa.IsaRHintOption.code, Isa.IsaRHintPushMut.code, Isa.IsaRHintRHint.code, Isa.IsaRHintVec.code,
   Isa.RawVecInnerFinishGrow3.code, Prove.DecodeClosure7Map.code, Prove.IsaOp.code,
   Prove.IsaRHint.code, Prove.VecVec.code, Prove.VecWithU32.code, Runtime.FinishGrowIsa.code,
   Verifier.HashKeccakF.code, Execute.HintsGPowClosure02.code, Field.F64Inv.code,
   Field.Gf264Frobenius.code]

/-- **The frozen first clause for the calls with `X`.** -/
def StartGap [Host] (rt : Runtime) (startStack : Nat) (tls : BitVec 64) (X : RtState → MachineData → Prop) : Prop :=
  ∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k →
    Kraken.label! Shim.startLabel = Host.addrOf k →
    ∀ σ x R buf cap, Shim.SpecOrAlloc (Host.addrOf k)
      (fun m ↦ σ.tls 0 = tls ∧ StackOffLive σ
        (rspOf m - BitVec.ofNat 64 startStack) (startStack + 8) ∧
        Shim.StartPre rt startStack (StartWrites tls) σ x R buf cap m ∧ X σ m)
      (StartPostTables rt startStack σ x)

/-- **The frozen second clause for the calls with `X`**, at main's laws `rowsHeld`, whose `Held` is `EventsAt`. -/
def SeedGap [Host] (rt : Runtime) (libcStack : Nat) (tls cell : BitVec 64) (off : Nat)
    (X : Input → ProverAsm.Model.Shim.Program → ExecOnce.Call → Bool → Prop) : Prop :=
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
    X x p c seg →
    let plan := planOf p
    let seed := seedOf p
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      SeedCall c st.data ∧ NoWrap (reg st.data .rsi) 48 ∧ WalkMem.InsMatch plan x.prog ∧
      ∃ planBuffers,
        let K := WalkMem.fixedKit (ExecOnce.eoReads c planBuffers) WalkMem.rowsHeld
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

open ProverX64V3Clmul.Shim.StartK in
/-- **The constant data of `start` in the form of its proof**: with `drop_glue::<CompiledProgram>`'s jump table and `KEYS`' `tls_index`, and the statics that `start` writes off the first part of them. -/
def StartData [Host] (startStack : Nat) (tls : BitVec 64) (σ : RtState) (m : MachineData) : Prop :=
  StartStatics σ m.dmem (ProverAsm.Statement.TranscriptTier.stackRegion m startStack) [(reg m .rdi, 296), (reg m .rdx, 32)] ∧ ∀ p, StartWrites tls p → ∀ r ∈ startRo, ¬ InRange r.1 r.2 p

/-- The parts of a run of `cpu::prove` up to a call of `execute_once`: the stack, the program's blocks, the rate, the runtime, the shared memory and the machine at `cpu::prove`'s entry,
and the program's blocks and the shared memory at the call. -/
structure RunStart where
  S0 : Nat
  bl0 : List ProverAsm.Model.End.HeapBlock
  rho : Nat
  σ0 : RtState
  H0 : BitVec 64 → Prop
  m0 : MachineData
  H : BitVec 64 → Prop
  bl : List ProverAsm.Model.End.HeapBlock

open ProverAsm.Contract.Prove.EntryImage in
/-- **The call `c` of `execute_once` is one that a run of `cpu::prove` makes**: the run's entry (`PublishStart`), the executor's image there (`ExecLoaded`) and `execute_once`'s precondition at `c`. -/
structure OnceRun [Host] (tls : BitVec 64) (off : Nat) (x : Input) (p : ProverAsm.Model.Shim.Program) (c : ExecOnce.Call) (seg : Bool) (w : RunStart) : Prop where
  start : PublishStart c.rt tls off w.S0 x p w.bl0 w.rho w.σ0 w.H0 w.m0
  loaded : ExecOnce.ExecLoaded (fun q ↦ callMine w.S0 w.m0 q ∨ HeldMem w.σ0 w.H0 q) w.σ0 w.m0 tls off
  pre : ExecuteOncePre (publishVocab tls off w.σ0 w.m0 w.m0.dmem) (fun q ↦ callMine w.S0 w.m0 q ∨ HeldMem w.σ0 w.H0 q) w.σ0 w.m0 ProverAsm.Model.End.Repr.callRepr c.rt
    (c.S + ExecOnce.frameSize) c.σ w.H x p w.bl seg c.m0

/-- **The stack of the call holds what the proof takes**: a claim of `segments::run`, the dispatch above it, and the library. -/
def OnceRoom (libcStack : Nat) (c : ExecOnce.Call) : Prop := libcStack + 5896 + ExecOnce.segRunFrame ≤ c.S

end

public section

variable [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {startStack libcStack workerStack : Nat} {tls cell : BitVec 64} {off : Nat}

/-- A body is in one of the three lists. -/
local macro "scode" : tactic => `(tactic| simp only [startCode, seedCode, dispatchCode, errorFormatCode, seedExtraCode, List.mem_append, List.mem_cons, true_or, or_true])

/-- Each body of the three lists is placed. -/
theorem placed_all (hpin : PinnedCalleePlacement fns (startCode ++ seedCode)) (h_extraBodies : seedExtraCode ⊆ fns.map Prod.snd) :
    ∀ b ∈ (startCode ++ seedCode) ++ seedExtraCode, ∃ k, Placed b k := fun b hb ↦ by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ((List.mem_append.1 hb).elim (fun h ↦ hpin.1 h) fun h ↦ h_extraBodies h)
  exact hpin.2 f hf

/-- **The code of `start`'s callees**, from the lists. -/
theorem startPlaced_of (P : ∀ b ∈ (startCode ++ seedCode) ++ seedExtraCode, ∃ k, Placed b k) : Shim.StartK.StartPlaced where
  finishGrow := P _ (by scode)
  finishGrowB7 := P _ (by scode)
  vecOp := P _ (by scode)
  vecRHint := P _ (by scode)
  vecF192 := P _ (by scode)
  vecU32 := P _ (by scode)
  decodeOp := P _ (by scode)
  fromUtf8 := P _ (by scode)
  rehash := P _ (by scode)
  insert := P _ (by scode)
  decodeHint := P _ (by scode)
  stringOf := P _ (by scode)
  extend := P _ (by scode)
  pushRHint := P _ (by scode)
  pushCol := P _ (by scode)
  pushElem := P _ (by scode)
  rhintDrop := P _ (by scode)
  optRHintVecDrop := P _ (by scode)
  rhintVecDrop := P _ (by scode)
  f192VecVecDrop := P _ (by scode)
  witnessVecDrop := P _ (by scode)
  hintsDrop := P _ (by scode)
  programNew := P _ (by scode)
  gPow := P _ (by scode)
  clmul := P _ (by scode)
  growOne2 := P _ (by scode)
  finishGrow2 := P _ (by scode)
  driftsort := P _ (by scode)
  median3 := P _ (by scode)
  driftSort := P _ (by scode)
  quicksort := P _ (by scode)
  rustAlloc := P _ (by scode)
  onceShim := P _ (by scode)
  onceClosure := P _ (by scode)
  fromIter := P _ (by scode)
  reserveIsa := P _ (by scode)
  finishGrowIsa := P _ (by scode)
  compiledDrop := P _ (by scode)
  keccakHash := P _ (by scode)
  keccakF := P _ (by scode)

/-- **The code of `execute_once`'s callees**, from the lists. -/
theorem onceCode_of (P : ∀ b ∈ (startCode ++ seedCode) ++ seedExtraCode, ∃ k, Placed b k) : ExecOnce.OnceCode := by
  refine .of_codes fun b hb ↦ P b ?_
  revert b
  simp only [ExecOnce.onceCode, List.forall_mem_cons]
  refine ⟨by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode,
    by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, by scode, ?_⟩
  exact fun _ h ↦ (List.not_mem_nil h).elim

/-! ## The first clause -/

open ProverX64V3Clmul.Shim.StartK in
/-- **`start`'s postcondition gives the frozen one**: after a success the `Once` word of `TABLES` is `0`, and its two buffers are live. -/
theorem startPostTables_of {S : Nat} {σ : RtState} {x : Input} {m m' : MachineData} (h : StartPostK shimRepr rt S (StartWrites (σ.tls 0)) (σ.tls 0) σ x m m') :
    StartPostTables rt S σ x m m' :=
  let ⟨σ', h1, h2, h3, h4, h5, _⟩ := h
  ⟨σ', h1, h2, h3, h4, fun hne ↦ ⟨h5.2.2.1.1, (h5.2.2.2.1 hne).1⟩⟩

open ProverX64V3Clmul.Shim.StartK in
/-- **The frozen first clause for the calls with the data and the statics that the proof takes.** -/
theorem start_of (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (P : ∀ b ∈ (startCode ++ seedCode) ++ seedExtraCode, ∃ k, Placed b k)
    (hE : ∀ σ, Spec (Kraken.label! Isa.LinuxHashmapRandomKeys.entryLabel) (ProverAsm.Runtime.Hrk.LeafPre rt libcStack σ) (ProverAsm.Runtime.Hrk.LeafPost rt libcStack σ))
    (hT0 : addrOf gPowTablesLabel ≠ 0) (hS : libcStack + 10608 + Shim.Start.fsz ≤ startStack) :
    StartGap rt startStack tls fun σ m ↦ StartData startStack tls σ m ∧ StaticsPre (StartWrites tls) tls σ m startStack := by
  intro k hk hl σ x R buf cap m ⟨ht, _, hpre, hdata, hst⟩
  obtain ⟨S, rfl⟩ : ∃ S, startStack = S + Shim.Start.fsz := ⟨startStack - Shim.Start.fsz, by omega⟩
  obtain ⟨_, hr⟩ := P ProverX64V3Clmul.Isa.RandomRandomState.code (by scode)
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, htls, hplt, _⟩, _⟩ := id hRC
  have hks : RandomStateSpecOr (fun _ ↦ False) rt S (StartWrites tls) tls := fun σ m hm ↦
    (RandomNew.randomState_specTo (Stp := fun _ ↦ False) (Pm := False) hr htls hplt (fun σ m h ↦ (hE σ m ⟨h.1.1, h.1.2.1.df, h.1.2.2⟩).mono fun _ h ↦ .inl h) (by omega) (by omega) σ m
      ⟨hm, False.elim⟩).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  have h := startSpecOr_of_contracts hk hl (startPlaced_of P) (.of_contracts hRC) hT0 (by omega) hks σ x R buf cap m ⟨hpre, hdata.1, hdata.2, hst⟩
  rw [hl] at h
  subst ht
  exact h.mono fun st h ↦ h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, startPostTables_of h3⟩) fun h ↦ (h.resolve_right id).1

/-! ## The second clause -/

omit [Host] in
/-- `rowsHeld`'s `Held` is the frozen `EventsAt`. -/
theorem rowsHeld_events : WalkMem.rowsHeld.Held = EventsAt := rfl

open ProverAsm.Model.End (HeapBlock elemsBlocks elemBlocks) in
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce in
/-- **The witness's columns are in the elements' own blocks**, in each memory that differs from the call's on the shared memory only. -/
theorem elems_src {V V' : ExecVocab} {Z H : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {So S1 : Nat} {x : Input} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}
    (h : ExecuteOncePre V Z σ0 m0 ProverAsm.Model.End.Repr.callRepr rt S1 σ H x p bl seg m) (hel : OwnElems σ H m p) {w : DataMem} (keep : ∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) :
    WitSrc (elemsBlocks m.dmem (reg m .rdx) 0 p.decoded.witness.length) w p.decoded.witness (witWe (onceCall V' rt So σ (HeldMem σ H) p { m with dmem := w })) := by
  obtain ⟨wb, hw, hwb⟩ := h.witness
  have hn : (p.decoded.witness.map (·.1)).length = p.decoded.witness.length := List.length_map _
  have off_ : ∀ {b : HeapBlock}, b ∈ σ.live → ¬ Meets H b → ∀ {q}, InRange b.1 b.2 q → ¬ HeldMem σ H q := fun hl hm _ hx ↦ free_off h.rt.2.2.1 hl hm hx
  have hsame : ∀ b ∈ wb, ∀ j < b.2, w.get? (b.1 + BitVec.ofNat 64 j) = m.dmem.get? (b.1 + BitVec.ofNat 64 j) := fun b hm j hj ↦
    keep _ (off_ (hwb b hm).1 (hwb b hm).2.1 (inRange_offset hj))
  have hlen : ∀ i < p.decoded.witness.length, ∀ b ∈ (reg m .rdx + BitVec.ofNat 64 (48 * i), 48) :: elemBlocks m.dmem (reg m .rdx + BitVec.ofNat 64 (48 * i)),
      ∀ j < b.2, w.get? (b.1 + BitVec.ofNat 64 j) = m.dmem.get? (b.1 + BitVec.ofNat 64 j) := fun i hi b hm j hj ↦ by
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨c, hc, hx⟩ := witness_array hw hi hj
      exact keep _ (off_ (hwb c hc).1 (hwb c hc).2.1 hx)
    · obtain ⟨g1, g2, -⟩ := hel b (List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hm⟩)
      exact keep _ (off_ g1 g2 (inRange_offset hj))
  have e := elems_same h.slice hlen
  rw [← e]
  exact hn ▸ witSrc_seed (c := onceCall V' rt So σ (HeldMem σ H) p { m with dmem := w }) (fun b hm ↦ by
    have hm : b ∈ elemsBlocks w (reg m .rdx) 0 p.decoded.witness.length := hn ▸ hm
    exact (h.rt.2.2.1.2.2 b (hel b (e ▸ hm)).1).2.1) rfl (hw w hsame)

open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce in
/-- **The frozen second clause for the calls that a run of `cpu::prove` makes** with the pool set up at its start, where the elements own their blocks and the stack has room. -/
theorem seed_of (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (P : ∀ b ∈ (startCode ++ seedCode) ++ seedExtraCode, ∃ k, Placed b k) (hdk : DfKept)
    (h_getenv : ProverAsm.Runtime.GetenvDbgProfSpec rt libcStack) (h_workerStack : libcStack + 8224 ≤ workerStack) :
    SeedGap rt libcStack tls cell off fun x p c seg ↦
      ValidInput x ∧ OnceRoom libcStack c ∧ ∃ w, OnceRun tls off x p c seg w ∧ ¬ PoolUninit w.m0.dmem ∧ OwnElems c.σ w.H c.m0 p := by
  intro x p c seg k ke ks pb tb pool hrt htls _ hk hke hks _ _ _ _ _ _ _ _ _ _ _ hsp hT hmf hmax hnames _ _ _ _ _ _ _ hP ⟨hv, hroom, w, hw, hwarm, hel⟩
  obtain ⟨rt', S', σ, names, mf, m⟩ := c
  obtain rfl : rt' = rt := hrt
  obtain rfl : mf = _ := hmf
  obtain rfl : names = _ := hnames
  obtain rfl : σ.tls 0 = tls := htls
  obtain rfl : cell = _ := hRC.1.2.1
  unfold OnceRoom at hroom
  obtain ⟨S, rfl⟩ : ∃ S, S' = S + segRunFrame := ⟨S' - segRunFrame, by simp only at hroom; omega⟩
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  simp only at hroom hmax hT hP hel
  have h2 : libcStack + 6128 + SegRun.workerFrame ≤ workerStack := by omega
  have h3 : libcStack + 6128 + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame := by omega
  -- the state's facts do not speak of the runtime's budget
  have hstart : PublishStart (rt'.withBudget libcStack) (σ.tls 0) off w.S0 x p w.bl0 w.rho w.σ0 w.H0 w.m0 := { hw.start with }
  have henv : EnvLookupSite (rt'.withBudget libcStack) (S + segRunFrame) off :=
    envLookup_once (P _ (by scode)) (P _ (by scode)) h_getenv hstart hRC (Nat.le_refl _) h3
  refine (seed_blocks (rt := rt') (Stp := ProverX64V3Clmul.Runtime.AllocAbort) (Cs := ProverX64V3Clmul.Runtime.AllocAbort) hk hks hke (onceCode_of P) hstart hw.loaded hsp hv hmax hRC (ProverX64V3Clmul.DispKit.LibDf.of_contracts hdk hRC) henv (Nat.le_refl _) h2 h3
    (fun _ h ↦ h) (fun _ h ↦ h) SegRun.Top.Prep.allocAbort_ok (.of_ready (fun _ h ↦ h) hwarm) { hw.pre with } hel (fun V d keep ↦ elems_src (rt := rt'.withBudget libcStack) { hw.pre with } hel keep) hT.2 hP).mono
      fun st a ↦ a.imp (fun h ↦ ⟨h.1, h.2.1⟩) fun ⟨T, r, t, ht, he⟩ ↦ ?_
  obtain ⟨a1, a2, pbs, bl, a3, a4⟩ := he
  have hr : eoReadsOf (callOf (rt'.withBudget libcStack) (S + segRunFrame) σ p m) (ProverAsm.Model.End.elemsBlocks m.dmem (reg m .rdx) 0 p.decoded.witness.length) pbs =
      eoReads ⟨rt', S + segRunFrame, σ, p.decoded.witness.map Prod.fst, p.decoded.mainFrame, m⟩ pbs := by
    rw [eoReads_eq]
    show _ = eoReadsOf _ (ProverAsm.Model.End.elemsBlocks _ _ 0 (List.length (p.decoded.witness.map Prod.fst))) _
    rw [List.length_map]
    rfl
  have hs : seedState (p.decoded.compiled p.decoded.hints) p.decoded.witness p.decoded.mainFrame x.input.word0 x.input.word1 = seedOf p := by
    unfold seedOf
    rw [Shim.StartProgram.publicInput hv hsp]
    rfl
  have hk' : IsaTablesKept r m.dmem st.data.dmem := ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩
  erw [hr, hs] at a4
  cases seg with
  | true =>
    have q := a4.2.2.1 (DispatchWrites ⟨rt', S + segRunFrame, σ, p.decoded.witness.map Prod.fst, p.decoded.mainFrame, m⟩ pool T) fun _ h ↦ h
    exact ⟨a1, a2, q.ins, pbs, a4.1, a4.2.1, r, S, T, bl, t, rfl, hk', a3, { q with }⟩
  | false => exact ⟨a1, a2, a4.2.2.2.ins, pbs, a4.1, a4.2.1, a4.2.2.1, r, S + 2448, bl, t, by show S + 2448 + WalkMem.walkFrame = S + segRunFrame; omega, hk', a3, { a4.2.2.2 with }⟩

/-! ## The frozen text -/

open ProverX64V3Clmul.Shim.StartK in
/-- **The frozen `executionSeed`, from what is proved and the named hypotheses.** Each hypothesis has its meaning beside it. A gap is the frozen clause for the calls that lack the fact. -/
theorem frozen_executionSeed_of
    -- The list of the linked functions has the 24 bodies that `start` and `execute_once` reach and the frozen lists do not name.
    (h_extraBodies : seedExtraCode ⊆ fns.map Prod.snd)
    -- `TABLES` of `isa::g_pow` are not at the address 0.
    (h_tablesNotNull : addrOf gPowTablesLabel ≠ 0)
    -- `start` has 10608 bytes of stack above the library's and its own frame. The frozen text gives 4720.
    (h_startStack : libcStack + 10608 + Shim.Start.fsz ≤ startStack)
    -- A worker has 8224 bytes of stack above the library's. The frozen text says nothing of it.
    (h_workerStack : libcStack + 8224 ≤ workerStack)
    -- The entropy function also gives nothing to the runtime, keeps the live blocks and the hole, and leaves its statics valid.
    (h_entropy : StartEntropy rt libcStack → ∀ σ, Spec (Kraken.label! Isa.LinuxHashmapRandomKeys.entryLabel)
      (ProverAsm.Runtime.Hrk.LeafPre rt libcStack σ) (ProverAsm.Runtime.Hrk.LeafPost rt libcStack σ))
    -- `getenv("DBG_PROF")` returns null at each call. The frozen text says it of `std::env::var` at the call's own shared memory.
    (h_getenv : ProverAsm.Runtime.GetenvDbgProfSpec rt libcStack)
    -- Clause 1: the constant data lack `drop_glue::<CompiledProgram>`'s jump table or `KEYS`' `tls_index`.
    (h_startData : StartGap rt startStack tls fun σ m ↦ ¬ StartData startStack tls σ m)
    -- Clause 1: the stack pointer is not 8 modulo 16.
    (h_startAlign : StartGap rt startStack tls fun _ m ↦ ¬ (rspOf m).toNat % 16 = 8)
    -- Clause 1: `KEYS` or the statics of `hashmap_random_keys` are not as the code needs them.
    (h_startKeys : StartGap rt startStack tls fun σ m ↦ ¬ KeysPre (StartWrites tls) tls σ m startStack)
    -- Clause 1: `TABLES` meet a live block or the constant data, the slot of `__errno_location` is not filled, or the entropy function reads what `start` writes.
    (h_startTables : StartGap rt startStack tls fun σ m ↦ ¬ StaticsPre (StartWrites tls) tls σ m startStack)
    -- Clause 2: the input is not valid.
    (h_validInput : SeedGap rt libcStack tls cell off fun x _ _ _ ↦ ¬ ValidInput x)
    -- Clause 2: the call has less stack than the proof takes: 2552 bytes more than the frozen room.
    (h_onceStack : SeedGap rt libcStack tls cell off fun _ _ c _ ↦ ¬ OnceRoom libcStack c)
    -- Clause 2: no run of `cpu::prove` makes the call.
    (h_ofRun : SeedGap rt libcStack tls cell off fun x p c seg ↦ ¬ ∃ w, OnceRun tls off x p c seg w)
    -- Clause 2: a run that starts with no pool makes the call, so the call can set the pool up, which can stop at any stop.
    (h_poolSetup : SeedGap rt libcStack tls cell off fun x p c seg ↦ ∃ w, OnceRun tls off x p c seg w ∧ PoolUninit w.m0.dmem)
    -- Clause 2: the blocks that the witness's elements name are not live blocks of their own.
    (h_ownBlocks : SeedGap rt libcStack tls cell off fun x p c seg ↦ ∃ w, OnceRun tls off x p c seg w ∧ ¬ ExecOnce.OwnElems c.σ w.H c.m0 p) :
    executionSeed fns rt startStack libcStack workerStack tls cell off := by
  intro hRC hE hpin hdk _
  have P := placed_all hpin h_extraBodies
  refine ⟨fun k hk hl σ x R buf cap m ⟨a1, a2, a3⟩ ↦ ?_, WalkMem.rowsHeld, rowsHeld_events,
    fun x p c seg k ke ks pb tb pool b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 ↦ ?_⟩
  · have key {X : RtState → MachineData → Prop} (h : StartGap rt startStack tls X) (hX : X σ m) := h k hk hl σ x R buf cap m ⟨a1, a2, a3, hX⟩
    by_cases d1 : StartData startStack tls σ m
    swap
    · exact key h_startData d1
    by_cases d2 : (rspOf m).toNat % 16 = 8
    swap
    · exact key h_startAlign d2
    by_cases d3 : KeysPre (StartWrites tls) tls σ m startStack
    swap
    · exact key h_startKeys d3
    by_cases d4 : StaticsPre (StartWrites tls) tls σ m startStack
    swap
    · exact key h_startTables d4
    exact key (start_of hRC P (h_entropy hE) h_tablesNotNull h_startStack) ⟨d1, d4⟩
  · have key {X : Input → ProverAsm.Model.Shim.Program → ExecOnce.Call → Bool → Prop} (h : SeedGap rt libcStack tls cell off X) (hX : X x p c seg) :=
      h x p c seg k ke ks pb tb pool b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 hX
    by_cases d1 : ValidInput x
    swap
    · exact key h_validInput d1
    by_cases d2 : OnceRoom libcStack c
    swap
    · exact key h_onceStack d2
    by_cases d3 : ∃ w, OnceRun tls off x p c seg w
    swap
    · exact key h_ofRun d3
    obtain ⟨w, hw⟩ := d3
    by_cases d4 : PoolUninit w.m0.dmem
    · exact key h_poolSetup ⟨w, hw, d4⟩
    by_cases d5 : ExecOnce.OwnElems c.σ w.H c.m0 p
    swap
    · exact key h_ownBlocks ⟨w, hw, d5⟩
    exact key (seed_of hRC P hdk h_getenv h_workerStack) ⟨d1, d2, w, hw, d4, d5⟩

/-- **The frozen text gives each clause for the calls with any `X`**, so each gap of `frozen_executionSeed_of`: no gap asks more than the frozen text. -/
theorem seedGaps_of_frozen (h : executionSeed fns rt startStack libcStack workerStack tls cell off) (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hE : StartEntropy rt libcStack)
    (hpin : PinnedCalleePlacement fns (startCode ++ seedCode)) (hdk : DfKept) (hS : libcStack + 4176 + 544 + Shim.Start.fsz ≤ startStack) :
    (∀ X, StartGap rt startStack tls X) ∧ ∀ X, SeedGap rt libcStack tls cell off X := by
  obtain ⟨h1, H, hH, h2⟩ := h hRC hE hpin hdk hS
  obtain rfl : H = WalkMem.rowsHeld := by
    cases H
    cases hH
    rfl
  exact ⟨fun _ k hk hl σ x R buf cap m ⟨a1, a2, a3, _⟩ ↦ h1 k hk hl σ x R buf cap m ⟨a1, a2, a3⟩,
    fun _ x p c seg k ke ks pb tb pool b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 _ ↦
      h2 x p c seg k ke ks pb tb pool b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30⟩

end

end Frozen.P06

#guard_axioms Frozen.P06.start_of
#guard_axioms Frozen.P06.seed_of
#guard_axioms Frozen.P06.frozen_executionSeed_of
#guard_axioms Frozen.P06.seedGaps_of_frozen
