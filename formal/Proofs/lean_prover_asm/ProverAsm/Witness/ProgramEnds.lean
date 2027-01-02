module

public import ProverAsm.Witness.CallerCall
public import ProverAsm.Witness.ColdLib
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramPath
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramRow
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationExactPlain
import all ProverAsm.Model.Execute.Interp
import all ProverAsm.Model.Execute.Plan
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Contract.Prove.RunCode
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Witness.WarmProve
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverX64V3Clmul.Execute.ExecOnce.WholeImageOf
import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Heavy

/-!
# The premises at `cpu::prove`'s call on one execution hold together on one host (x86-64)

`ProgramPremises` lists the premises that the end theorems from `cpu::prove`'s call share, all but the replay of the statement's execution (`replayParts_of_execute` of the package `prover_end` gives it for each input):
`program_execution_path`, `program_call_row`, `call_row`, and `publication_exact_plain` with its two conditions on the program's serial run. The examples below derive each of them from it.

- **`warm_program`**: they hold together, with no premise, on `ColdLib.host2` at the state of `Witness/CallerCall.lean`, with the program in the C entry's layout.

**It is a consistency example on a model library**, with the limits of that file: no real process, a program of one instruction, no hint. The pool is set up at the call, so the ends of a cold setup are not reached. A program with no hint has no marked place, so `GrowsAfterMarks`
asks nothing of it. The execution is some one that exists (`trace_exists`). That Prove comes to this state from its entry is not said.
-/

namespace ProverAsm.Witness.ProgramEnds

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimShape)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (GrowsAfterMarks run0)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram ProverAsm.Witness.CallHost ProverAsm.Witness.ColdLib
open ProverX64V3Clmul.DispKit (PoolOwn TopoOwn Trace trace_exists)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Wave0 (Completed)

public section

attribute [local instance high] instLabelsOfHost

/-- **The premises at `cpu::prove`'s call on one execution `r`**, with the program's serial run (`y`, `es`). -/
structure ProgramPremises [Host] (rt : Runtime) (T Sw S Sc ke kp k ks kw : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (m : MachineData)
    (r : Nat → MachineState) (y : WalkState GPow) (es : List Emit) : Prop where
  fits : ProverAsm.Model.Segments.eventsFit x.adv = true
  list : ListPlaced
  more : MorePlaced
  execution : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke
  cpuProve : Placed ProverX64V3Clmul.Prove.CpuProve.code kp
  once : Placed ExecuteExecuteOnce.code k
  segments : Placed SegmentsRun.code ks
  walk : Placed ExecuteMem.code kw
  link : BuildRunLink
  secs : ∃ szs secs p q v, LayoutSecs szs secs p q v
  library : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off
  getenv : GetenvDbgProfSpec rt rt.budget
  claimStack : rt.budget + 6128 ≤ Sc
  workerStack : Sc + SegRun.workerFrame ≤ Sw
  callerStack : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame
  valid : ProverAsm.Statement.ValidInput x
  rate : 1 ≤ x.rho ∧ x.rho ≤ 4
  call : ProgramCall shimShape rt T σ x program bl tb off H m
  made : ProverX64V3Clmul.Shim.StartProgram x program
  trace : Trace r
  base : (r 0).data.fsBase = Host.tp
  entry : r 0 = ⟨m, Host.addrOf kp⟩
  start : PublishStart rt tb off T x program bl x.rho σ H m
  completed : Completed x program y es
  grows : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow}, SerialRun x program m1 y es → GrowsAfterMarks (onePlan program) (m1, run0 (onePlan program), #[]) y

section
variable [Host] {rt : Runtime} {T Sw S Sc ke kp k ks kw : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off : Nat} {H : BitVec 64 → Prop} {m : MachineData}
  {r : Nat → MachineState} {y : WalkState GPow} {es : List Emit}

/-! ## They are the premises of the end theorems -/

example (h : ProgramPremises rt T Sw S Sc ke kp k ks kw σ x program bl tb off H m r y es) := fun {Block szs secs p q v} (E : LayoutSecs szs secs p q v) ↦
  program_execution_path (Block := Block) h.fits h.list h.more h.execution h.cpuProve h.once h.segments h.walk h.link E h.library h.getenv h.claimStack h.workerStack h.callerStack h.valid h.rate h.call.pre.2.1 h.call h.made (hr := h.trace) (hbase := h.base) (h0 := h.entry)

example (h : ProgramPremises rt T Sw S Sc ke kp k ks kw σ x program bl tb off H m r y es) := fun {Block szs secs p q v} (E : LayoutSecs szs secs p q v) ↦
  program_call_row (Block := Block) h.fits h.list h.more h.execution h.cpuProve h.once h.segments h.walk h.link E h.library h.getenv h.claimStack h.workerStack h.callerStack h.valid h.rate h.call.pre.2.1 h.call h.made (hr := h.trace) (hbase := h.base) (h0 := h.entry)

example (h : ProgramPremises rt T Sw S Sc ke kp k ks kw σ x program bl tb off H m r y es) := fun {Block szs secs p q v} (E : LayoutSecs szs secs p q v) ↦
  call_row (Block := Block) (b := progCtx kp rt T σ m) (c := 0) (Hm := fun _ ↦ H) (X := fun _ _ ↦ True) (Y := fun _ _ _ _ _ _ ↦ True) h.fits (fun _ ↦ setupsEnd_run (b := progCtx kp rt T σ m) h.trace h.base h.library) h.list h.more h.execution h.cpuProve h.once h.segments h.walk h.link E
    h.library h.getenv h.claimStack h.workerStack h.callerStack h.valid h.rate h.trace h.base (h.entry.trans (by rw [show Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel = Host.addrOf kp from h.cpuProve.label (j := 0) rfl])) (fun n _ ↦ h.entry ▸ Trace.runs h.trace (Nat.zero_le n)) h.call.pre.2.1 (h.call.atProve h.made kp) h.start h.call.loaded h.call.tables
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (start := fun _ _ _ _ _ ↦ trivial)

example (h : ProgramPremises rt T Sw S Sc ke kp k ks kw σ x program bl tb off H m r y es) := fun {szs secs p q v} (E : LayoutSecs szs secs p q v) ↦
  publication_exact_plain (b := progCtx kp rt T σ m) (Hm := fun _ ↦ H) h.fits h.list h.more h.execution h.cpuProve h.link E h.library h.getenv h.claimStack h.workerStack h.callerStack h.valid h.rate h.call.pre.2.1 (h.call.atProve h.made kp) h.call.apart h.call.loaded h.completed h.grows

end

/-! ## The witness -/

/-- The program has no hint, so no marked place. -/
theorem no_mark (pc : Nat) : ProverAsm.Model.Execute.interpMark (onePlan wProgram) pc = none := by
  cases pc <;> rfl

attribute [local instance high] host2

/-- **The premises at `cpu::prove`'s call hold together**, with no premise. -/
theorem warm_program : ∃ rt T Sw S Sc ke kp k ks kw σ bl tb off H m r y es,
    ProgramPremises rt T Sw S Sc ke kp k ks kw σ ProverAsm.Witness.EntryLoaded.wInput wProgram bl tb off H m r y es ∧ ∃ ex, ProverAsm.Witness.EntryLoaded.wInput.execution = .ok ex := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨kp, ke, Sw, P, -⟩ := call_premises shaped_shim
  obtain ⟨⟨k, hk⟩, ⟨ks, hks⟩, -⟩ := execFns_of_listPlaced P.list P.more
  obtain ⟨-, c2, -⟩ := execCode_of_listPlaced P.list
  obtain ⟨kw, hkw⟩ := c2 ExecuteMem.code (by simp only [SegRun.Top.segRunCode, WalkMem.walkMemCode, List.mem_append, List.mem_cons, true_or])
  obtain ⟨_, hex⟩ := P.halts
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute P.valid P.made hex
  obtain ⟨Sc, hL, l1, l2, l3⟩ := proveLibraryDf_of_stacks P.runtime P.df P.stack P.worker
  obtain ⟨r, hr, h0⟩ := trace_exists (fun _ h ↦ False.elim h) ⟨_, Host.addrOf kp⟩
  exact ⟨_, _, Sw, _, Sc, ke, kp, k, ks, kw, _, _, _, _, _, _, r, y, es, {
    fits := P.reads
    list := P.list
    more := P.more
    execution := P.execution
    cpuProve := P.prove
    once := hk
    segments := hks
    walk := hkw
    link := P.link
    secs := P.secs
    library := hL
    getenv := P.getenv
    claimStack := l1
    workerStack := l2
    callerStack := l3
    valid := P.valid
    rate := P.rate
    call := P.call
    made := P.made
    trace := hr
    base := by rw [h0]; rfl
    entry := h0
    start := publish_start P.call.pre P.call.shared P.call.apart P.rate P.link.path
    completed := ⟨hser.frame, by decide, m1, hser.start, hser.walk, hser.rows⟩
    grows := fun _ t _ ht ↦ by
      rw [no_mark] at ht
      cases ht }, P.halts⟩

end

#guard_axioms warm_program

end ProverAsm.Witness.ProgramEnds
