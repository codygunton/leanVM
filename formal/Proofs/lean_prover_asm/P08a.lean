import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteWith
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
import ProverX64V3Clmul.Execute.SegRun.Top.FinDrops
import ProverX64V3Clmul.Execute.ExecOnce.EnvSteps
import ProverX64V3Clmul.Runtime.SetupStop
import ProverX64V3Clmul.Shim.CpuProveCuts
import ProverX64V3Clmul.Shim.ProgramNew.Contract
import ProverX64V3Clmul.Shim.ProveExec.RunRepr
import ProverAsm.Contract.Bus.LayoutDrop
import ProverAsm.Contract.Prove.RunRows
import ProverAsm.Contract.Prove.ColdStatics
import ProverAsm.Contract.Prove.TranscriptInit
import ProverAsm.Model.End.Replay
import ProverAsm.Model.Execute.EmitMatch
import ProverAsm.Model.Segments.SegEmits

/-!
Wave 0, P.08. Interfaces from `b9b-fix` (`eb503720c4897d7c43a75ccde9d79b9d0f2e727f`).
These are proof targets, not trusted assumptions. `4690` is a return to the
segment loop, not the executor's publication. The latter is visible at
`CpuProve:23`, before its copy at `31` and the call to `prove_execution`.
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Pool.FinishCall
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage (LinkOk FileAt LoaderAt proveImage)

/-- **P.08a — nonempty finish: fixups, counts and all six appends.**
Sources: `segments.rs` (`finish`), `trace.rs` (`RowSet::append`), pinned
`SegmentsRun:3625–4690`, and `AtFin.finish_to_drops`. The same precedent
contains the exact conditional body theorem on this base. P.07 supplies `AtFin`
from the successful workers; `finG` reads their real arrays, not supplied
surrogates. P.04 supplies placement, stack and memory callees; P.05 supplies
`AtSite` and the joined claim contract (including inline claims). The
`Left` result and the live lanes survive the outputs' drops. `AtStop` is the
existing body's scoped alternative, not a returning receipt or a classification
of the cause of a stop. No-segment and empty-table publication is P.08b. -/
def P08AppendCountFixup [Host] : Prop :=
  ∀ (c : Execute.SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (P : PoolPlace) (l0 : Nat → BitVec 64 × Nat) (z : StackParts)
    (kt kc ka kd ks kk ko kr kg Sf : Nat),
    AtFin c s t yp p n es' bl own σ tb st →
    SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    AtSite c P σ l0 tb (bl ++ own) st.data.dmem → z.Fit (c.S + Execute.WalkMem.walkFrame) P.Sd →
    Placed Execute.SegmentsRun.code c.k → Placed Execute.ExecuteRunClosure02.code kt →
    Placed Execute.FinishClosure2Closure0.code kc → Placed Execute.RowSetAppend.code ka →
    Placed Execute.TraceRowsClosure0.code kd → Placed Execute.TraceRowsClosure03.code ks →
    Placed Execute.TraceRowsClosure02.code kk → Placed DropGlue.RunVec2.oCode ko →
    Placed DropGlue.RowSet.rsCode kr → Placed DropGlue.Seg.sCode kg →
    DfKept → ClaimDrains c.rt P.Sd P.cell P.off → 208 ≤ P.Sd → c.rt.budget ≤ P.Sd →
    ReserveSpecFor coreReserveSym 200 8 true c.rt z.Sr → MemcpySpec z.Sm → RustAllocSpec c.rt z.Sa →
    GrowOneSpecFor eventGrowOneSym 32 8 c.rt z.Sap → MallocSpec c.rt z.Sap →
    ReserveSpecFor coreReserveSym 24 8 true c.rt z.Sap → TlsGetAddrSpec c.rt z.Sap (P.tbs 0) →
    PltJmp "__tls_get_addr" → FreeSpec c.rt z.Sap → FreeSpec c.rt Sf → Sf + 80 ≤ z.Sap →
    ∃ (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)) (F : FinG),
      F = finG c P σ l0 st.data.dmem obl fx z ∧ F.RowSetForm F.d ∧
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem)
          (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
          (σ' : RtState) (pp : BitVec 64) (m : MachineData) (σE : RtState) (l : Nat → BitVec 64 × Nat),
          F.FixOut c.rt σ1 l1 m1 ∧ F.CntOut c.rt σ1 l1 m1 σ2 l2 m2 b ∧ AtR c.k 4690 F.R st' ∧
          F.Left c.rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σE l st'.data.dmem ∧
          (∀ r : RowSet, r.WF → RowSetIn F.d F.rows r.toTables →
            RowSetIn st'.data.dmem F.rows (r.append (F.readParts m2)).toTables) ∧
          ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here c.rt σ2 l2 m2 d1 dS σ' hh pp m ∧
            (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧ BytesAt st'.data.dmem hh.ptr ((F.C σ2 m2).at d1).BE) st

private abbrev Program := ProverAsm.Model.Shim.Program
private abbrev PublishedRun := ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)

/-- P.08b oracle: one successful serial observation of the actual planned input.
The two walk judgments bind the final state and the emitted instructions to the
same seeded interpreter. This fixes the expected result, not the machine route:
inline, segmented and replayed runs must publish the same observation. -/
def Completed (x : Input) (program : Program) (y : WalkState GPow) (es : List Emit) : Prop :=
  let d := program.decoded
  let plan := (ProverAsm.Model.Execute.planNew (d.compiled d.hints) d.witness).1
  let input := (x.input.word0, x.input.word1)
  plan.mainFrame < ProverAsm.Model.Execute.maxCells ∧ ProverAsm.Model.Execute.givenTwice d.witness = false ∧
  ∃ m, ProverAsm.Model.Segments.startMem GPow plan input = .ok m ∧
    let initial : WalkState GPow := (m, ProverAsm.Model.Segments.run0 plan, #[])
    ProverAsm.Model.Segments.Walk (ProverAsm.Model.Segments.execInterp plan) .never initial (.ok (false, y)) ∧
    ProverAsm.Model.Segments.WalkRows (ProverAsm.Model.Segments.execInterp plan)
      (ProverAsm.Model.Segments.memEmit plan x.prog) .never initial es

/-- P.08b reference `Execution`, from the same final state as the ordered lane
array. `counts` is the exclusive exponent bound in `execute_once`; it is not
`build`'s (possibly larger) power-table span. -/
def publishedRun (program : Program) (y : WalkState GPow) (es : List Emit) : PublishedRun :=
  let n := program.decoded.prog.length
  let e := ProverAsm.Model.Segments.toExecution y
  let bcs := Array.ofFn (n := n) fun i ↦ y.2.1.bytecodeCount i.val
  let rows := (ProverAsm.Model.Trace.record es
    ⟨RowSet.new, Array.replicate n 0, Array.replicate e.mem.len 0⟩).rows.toTables
  ⟨e.mem, e.cycles, e.memUsed, e.unconstrainedReads.toList,
    ⟨rows, bcs, 1 + max (bcs.foldl max 0) y.1.counts⟩⟩

/-- P.08b's replay side for build-eligible executions. The successful trusted
`Input.execution` pins the image; `ReplayFacts.replay` pins the ordered `Step`
array. Neither the recorded rows nor their agreement are premises. The proof
route is `executeOnce_emits_compiled`, `Trace.record_entries`, and the counter,
memory and ordered-lanes relations. The read-sum condition of `record_entries`
is separate from `ReplayFacts.size`: use the executor's `maxSteps` and the
per-opcode upper bound of 30 accesses. -/
def ReplayRows [Kraken.Labels] (x : Input) (layout : MachineData) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop :=
  ValidInput x → ∀ specRun : LeanVM.Semantics.Execution x.prog, x.execution = .ok specRun →
    ∀ replay : ProverAsm.Model.End.ReplayFacts x.prog x.input specRun,
      ProverAsm.Contract.Prove.RunRows x.prog specRun.memory replay.steps a ∧
        let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
        loc.progLen layout = 2 ^ x.prog.logSize ∧ loc.memLen layout = 2 ^ specRun.logMemorySize ∧
          loc.rows layout = ProverAsm.Contract.Prove.rowCounts x.prog specRun.memory replay.steps

/-- Same-invocation reachability: one may arrive at a boundary but may not
execute past it to witness a later invocation. -/
private def Before [Host] (exits : List Int64) (post : MachineState → Prop) (src : MachineState) : Prop :=
  Eventually (fun st next ↦ st.pc ∉ exits ∧ step1 Host.exe st next) post src

/-- P.08b heap and byte representation at a named consumer, using the actual
`runRepr` and its allocator owners. Absence of reads, rows or lanes is encoded
as a length, never as exemption from representation or ABI. -/
def ExecutionPacket [Kraken.Labels] (rt : Runtime) (σ : RtState) (ea va : BitVec 64)
    (e : PublishedRun) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
    (d : DataMem) : Prop :=
  (runRepr Unit).execAt d ea e ebl ∧ (runRepr Unit).vecAt d va ks kbl ∧
    NoWrap ea 296 ∧ NoWrap va 24 ∧
    RtAt rt σ d ∧ BlocksLive σ d (ebl ++ kbl) ∧ Disjoint (ebl ++ kbl)

/-- P.08b's projection at the actual build entry. The layout value comes
from the admitted layout return, not a new choice of layout or lane buffer. -/
def BuildExecutionInputs [Kraken.Labels] (rt : Runtime) (σ : RtState) (x : Input)
    (prog : Array ProverAsm.Model.Witness.Tables.Op) (e : PublishedRun)
    (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
    (L : ProverAsm.Model.Layout.LayoutRs) (layout d : MachineData) : Prop :=
  let loc := ProverAsm.Contract.Layout.proveBuildLoc
  ExecutionPacket rt σ (loc.exec d) (loc.blocks d) e ks ebl kbl d.dmem ∧
  ∃ a : ProverAsm.Contract.Layout.BuildArgs,
    a.At loc d d.dmem ∧ a.layout = L ∧
    (∀ b ∈ a.taken ++ ProverAsm.Contract.Layout.traceBlocks d.dmem (off (loc.exec d) 56) ++
        ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks L d.dmem (loc.layout d), b ∈ σ.live) ∧
    ReplayRows x layout a ∧
    a.prog = prog ∧ a.mem = imageOf e.mem ∧ a.trace = e.trace.rows ∧
    a.bytecodeCount = e.trace.bytecodeCount ∧ a.counts = e.trace.counts ∧
    a.cycles = e.cycles ∧ a.memUsed = e.memUsed ∧ a.blocks = ks.lanes.toArray ∧
    a.run.span = max (max e.memUsed prog.size) e.trace.counts ∧
    ProverAsm.Contract.Layout.CountsBelowSpan a ∧ ProverAsm.Contract.Layout.BytecodeCountsBelow a

/-- P.08b/P.04–P.05: concrete external contracts used by the publication
proof. `env` is the pinned unset `DBG_PROF` call, not a generic environment
oracle. `drain` is at the loaded worker-id cell; it does not assert a job
postcondition or assume a ready pool at entry. -/
structure PublicationCalls [Host] (rt : Runtime) (Sr Sd Si : Nat) (tb : BitVec 64) (tlsOff : Nat) : Prop where
  df : DfKept
  malloc : MallocSpec rt Sr
  calloc : CallocSpec rt Sr
  realloc : ReallocSpec rt Sr
  free : FreeSpec rt Sr
  memcpy : MemcpySpec Sr
  memset : MemsetSpec Sr
  tls : TlsGetAddrSpec rt Sr tb
  tlsPlt : PltJmp "__tls_get_addr"
  topo : TopologyInitSpec rt Si tb
  pool : PoolInitSpec rt Si tb tlsOff
  once : OnceCallSpec rt Si
  drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) tlsOff
  env : ∀ c : Execute.ExecOnce.Call, c.rt = rt → Execute.ExecOnce.EnvLookupP c

/-- P.08b/C5.01 bytes for the pinned transcript initialization. The program's
IV is the hash of the canonical stacked bytecode (`LateImage.iv_bytes` and
`start_okOr`), not a digest supplied by the caller. The two public scalars
have three little-endian limbs each (`LateImage.pi_bytes`). -/
def TranscriptSeedBytesAt (x : Input) (programBase publicBase : BitVec 64) (d : DataMem) : Prop :=
  BytesAt d (off programBase 184) (LeanVM.Protocol.KeccakHash.digestBytes
    (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords x.prog))) ∧
  BytesAt d publicBase (ProverAsm.Contract.Transcript.piBytes (LeanVM.publicInputDigest x.input))

/-- P.08b/C5.01 build-entry seed: `layout_of`'s successful exit saves the
public-input pointer at `472(%rsp)` and leaves the program in R12. -/
def BuildTranscriptSeedAt (x : Input) (publicBase : BitVec 64) (m : MachineData) : Prop :=
  ProverAsm.Runtime.WordAt m.dmem (ProverAsm.Statement.Commit.X64.frameAt m 472) 8 publicBase.toNat ∧
  TranscriptSeedBytesAt x (ProverAsm.Contract.Layout.proveBuildLoc.program m) publicBase m.dmem

/-- P.08b/P.10's constructor-owned tables, excluding the cold `3` arm of
`GPowTablesAt`. The successful arm of `ProgramNewPost` supplies precisely the
live buffers and mapped `COMPLETE` word. This is P.06's `IsaTablesReady`:
`StartPostTables` supplies it from the real successful start and
`IsaTablesKept` carries that constructor state through execution seeding.
It is not a top-level readiness assumption and says nothing about the pool
or bounded-dlog `TABLE`. -/
def BuildProgramPowersAt [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  GPowTablesAt σ d ∧ ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0

/-- P.08b framing for the already constructed tables: if P.06 produced them
at `cpu::prove` entry, the same static, buffers and live owners survive.
`TablesOk` at entry gives placement for both cold and built states. -/
def ProgramPowersPreserved [Kraken.Labels] (σ σ' : RtState) (d d' : DataMem) : Prop :=
  BuildProgramPowersAt σ d →
    BuildProgramPowersAt σ' d' ∧ gPowBlocks d' = gPowBlocks d ∧
    (∀ i < 56, d'.get? (off (addrOf gPowTablesLabel) i) = d.get? (off (addrOf gPowTablesLabel) i)) ∧
    (∀ b ∈ gPowBlocks d, ∀ i < b.2, d'.get? (off b.1 i) = d.get? (off b.1 i))

/-- **P.08b — execution publication and its actual layout/build consumers.**
Sources: `cpu/execute.rs` (`execute_as`, `execute_once`), `cpu/mod.rs`
(`prove`, `prove_execution`), `Contract.Prove.RunRepr` and `Contract.Layout`.
P.04/P.05 supply placement and the actual runtime (including the unset
`DBG_PROF` lookup); `MemcpySpec` is the copy at `CpuProve:30`.
P.06 supplies the completed run and P.08a supplies the nonempty append via
P.07. From the actual ABI entry, the machine reaches its first `CpuProve:23`
with the relational publication post, or the allocation/setup alternative
`ColdStop`. There is no preselected output machine state: the relation
permits different unspecified flags and concrete allocations. From a
return without unwritten reads, the same invocation must reach layout `69`,
with its actual execution inputs and the layout fragment's entry predicate.
For composition, the separate layout implementation must supply its concrete
`LayoutOfSpec` and the `69` to `118`/`112` fragment contract. In that case the
same prefix yields an admitted build entry carrying that layout and the same
execution and lanes, the range refusal, or a named stop, not a later
invocation. This conditional composition does not award layout proof credit
or supply build allocation, TLS or its ready-state proof.
Candidate witness shapes (not receipts): the SET/JUMP plain-loop fixture from
`segments/tests.rs` (zero KECCAK lanes), and `keccak_steps_are_the_serial_ones`
for a nonempty joined path and its shifted-frame serial control. A deployed
witness must reach `23`, `69`, and, when admitted, `118` on the same image;
the pooled case must observe a genuine worker claim and join, cold and
retained as applicable. Changing a published row, a counter, a page value,
the order of different lane states, or the pointer used by the consumer
changes the required representation. -/
def P08ExecutionPublication [Host] : Prop :=
  ∀ (kp kx ko ke S Sr Sd Si Sl : Nat) (rt : Runtime) (σ : RtState) (tb : BitVec 64)
    (tlsOff : Nat) (x : Input) (program : Program)
    (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (m : MachineData),
    Placed Prove.CpuProve.code kp → Placed Execute.ExecuteExecuteWith.code kx →
    Placed Execute.ExecuteExecuteOnce.code ko → Placed Prove.CpuProveExecution.code ke →
    LinkOk proveImage → FileAt proveImage m.dmem → LoaderAt proveImage tlsOff m → σ.tls 0 = tb →
    Shim.ProgramNew.TablesOk σ m S [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)] →
    StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) →
    PublicationCalls rt Sr Sd Si tb tlsOff → Sr + 1024 ≤ S → Sl + 3968 ≤ S →
    x.RateOk → ValidInput x → Shim.StartProgram x program →
    Shim.CpuProvePre shimRepr rt S σ x program bl x.rho m → Completed x program y es →
    let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
    let e := publishedRun program y es
    let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
    let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
    let exits := [retOf m, Host.addrOf (kp + 67)]
    Before [retOf m, Host.addrOf (kp + 23)] (fun out ↦
      ProverX64V3Clmul.DispKit.ColdStop out ∨
      (out.pc = Host.addrOf (kp + 23) ∧
      rspOf out.data = rspOf m - 1016#64 ∧ out.data.df = false ∧
      reg out.data .r12 = reg m .rsi ∧
      let ea := off (rspOf out.data) 376
      ∃ σO ebl kbl,
      ProverAsm.Runtime.wordOf out.data.dmem ea 8 ≠ 2 ^ 64 - 1 ∧
      (∀ b ∈ bl, b ∈ σO.live) ∧
      TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) out.data.dmem ∧
      ExecutionPacket rt σO ea (rspOf out.data) e ks ebl kbl out.data.dmem ∧
      ProgramPowersPreserved σ σO m.dmem out.data.dmem ∧
      (e.unconstrainedReads = [] →
        Before (Host.addrOf (ke + 69) :: exits) (fun layout ↦
          layout.pc = Host.addrOf (ke + 69) ∧ reg layout.data .rsi = reg m .rsi ∧
          reg layout.data .r8 = reg m .r8 ∧
          TranscriptSeedBytesAt x (reg layout.data .rsi) (reg layout.data .r8) layout.data.dmem ∧
          loc.progLen layout.data = prog.size ∧ loc.memLen layout.data = e.mem.len ∧
          (∀ i : Fin 6, (loc.rows layout.data)[i] = (Shim.ProveExec.rowCounts e.trace).getD i.val 0) ∧
          ∃ σL,
            ExecutionPacket rt σL (ProverAsm.Contract.Layout.execAt layout.data) (reg layout.data .rcx)
              e ks ebl kbl layout.data.dmem ∧
            ProgramPowersPreserved σ σL m.dmem layout.data.dmem ∧
            ProverAsm.Contract.Layout.LayoutOfFragPre rt (Sl + 8) σL loc layout.data ∧
            (ProverAsm.Contract.Bus.Callees.LayoutOfSpec rt Sl →
              ProverAsm.Contract.Layout.LayoutOfFragSpec rt (Sl + 8) Sl
                (Host.addrOf (ke + 69)) (Host.addrOf (ke + 118)) (Host.addrOf (ke + 112)) loc →
              Before (Host.addrOf (ke + 118) :: Host.addrOf (ke + 112) :: exits) (fun next ↦
                (next.pc = Host.addrOf (ke + 118) ∧ rspOf next.data = rspOf layout.data ∧
                  ProverAsm.Contract.Layout.LayoutOfFragOk rt (Sl + 8) σL loc layout.data next.data ∧
                  ProverAsm.Contract.Layout.proveBuildLoc.liveIn next.data ∧
                  ProverAsm.Contract.Layout.proveBuildLoc.program next.data = reg m .rsi ∧
                  BuildTranscriptSeedAt x (reg m .r8) next.data ∧
                  (reg next.data .r13).toNat = x.rho ∧ next.data.df = false ∧
                  (rspOf next.data).toNat % 16 = 0 ∧
                  ∃ σB, ProverAsm.Contract.Layout.FragRt rt (Sl + 8) σL σB (InRegions (loc.frame layout.data))
                      layout.data next.data ∧
                    ProverAsm.Contract.Layout.OwnFrame σB 2888 next.data ∧
                    RtPre rt (Sl + 8) σB next.data ∧
                    ProgramPowersPreserved σ σB m.dmem next.data.dmem ∧
                    BuildExecutionInputs rt σB x prog e ks ebl kbl (loc.layoutRs layout.data)
                      layout.data next.data) ∨
                (next.pc = Host.addrOf (ke + 112) ∧
                  ProverAsm.Contract.Layout.LayoutOfFragErr rt (Sl + 8) σL loc layout.data next.data) ∨
                AtStop next) layout)) out))) ⟨m, Host.addrOf kp⟩

/-- **P.08a.** The checked body theorem on this base. -/
theorem p08AppendCountFixup [Host] : P08AppendCountFixup := by
  intro c s t yp p n es' bl own σ tb st P l0 z kt kc ka kd ks kk ko kr kg Sf h h0 hS hz hp hpT hpC hpA hpD hpS hpK hpO hpR hpG hdk hd h208 hbud
    hres hcpy halloc hgrow hmal hres24 htls hplt hfree hfreeO hSf
  exact h.finish_to_drops h0 hS hz hp hpT hpC hpA hpD hpS hpK hpO hpR hpG hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 htls hplt hfree hfreeO hSf

end ProverX64V3Clmul.Wave0

#print axioms ProverX64V3Clmul.Wave0.p08AppendCountFixup
