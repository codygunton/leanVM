module

public import ProverX64V3Clmul.Execute.ExecOnce.CallOnEach
import ProverAsm.Contract.Prove.Handoff.FaultPublish
import ProverAsm.Contract.Prove.Handoff.LateUnwritten
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultNarrow
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverX64V3Clmul.Execute.ExecOnce.WholeSteps
import ProverAsm.Heavy

/-!
# One call of `cpu::prove` for any valid input, in one given execution: its parts, or its error (x86-64)

One modeled execution `r` of a call of `cpu::prove` on a program in memory is given, for a valid input whose hints fit (`eventsFit`) and a rate in `1..=4`. **`call_any`** goes by the statement's executor and by the run's stack:

1. the executor halts and the stack is in range: `CallEach`, all that is said of a call that comes to 2658;
2. it halts and the stack is too large: `r` comes to a state in `LateStop`: `cpu::prove`'s return with this error, or a stop (`CallHalt`);
3. it fails: `r` comes to a state in `FaultStop`: the return with an error whose code and `pc` the statement allows (`fault`), the return with the error of a read of a cell that nothing wrote (`noted`), or a stop (`CallHalt`).

The error of the rate is no end, since the rate is in `1..=4`.

**A stop is the same in all three cases** (`CallHalt`): a failed allocation, or a stop inside a setup of `TOPOLOGY` or `POOL` that `r` itself calls, and that only if the pool was not set up at the entry (`CallHalt.warm`). Outside the two setups, a capacity overflow in `segments::run` is no `CallHalt`, for a run that fails too: that is `eventsFit`. In the first case `CallOn.seed` still names the wider list `ClaimStop` at the first dispatch.

**Not said**: which case an input is in; that is a fact of the statement's executor. How `cpu::prove`'s caller reports an error. Anything after 2658. That an execution exists.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Execute (ExecError WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OrOff Runs SetupStopOf SetupsEnd Trace eventually_runsBy)
open ProverX64V3Clmul.Shim (StartProgram cpuProveLabel)

@[expose] public section

/-- **A state of the execution `r` that ends a call of `cpu::prove` whose stack is too large**, for the program's serial run `y`, `es`. -/
inductive LateStop [Host] (Block : Type) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (st : MachineState) : Prop
  /-- The return to the caller, with that error. -/
  | late (ret : CpuLateReturn (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) b.rt b.S b.σ₀ H x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ b.m0 st)
  /-- A failed allocation, or a stop inside a setup that `r` calls. -/
  | stopped (stop : CallHalt r b tb off cd st)

/-- **A state of the execution `r` that ends a call of `cpu::prove` for an input on which the executor fails.** -/
inductive FaultStop [Host] (Block : Type) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (st : MachineState) : Prop
  /-- The return with an error that the statement allows. -/
  | fault {err : ExecError} (fails : RunFails x program err) (allowed : x.FaultsWith err.fault.code err.pc) (ret : CpuFaultReturn Block (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) b.rt b.S b.σ₀ H x program err b.m0 st)
  /-- The run read a cell that was not written: the return with that error. -/
  | noted {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (serial : SerialRun x program m1 y es) (noted : y.1.unwrittenReads ≠ #[]) (reads : x.ReadsUnwritten)
      (ret : CpuLateReturn (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) b.rt b.S b.σ₀ H x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ b.m0 st)
  /-- A failed allocation, or a stop inside a setup that `r` calls. -/
  | stopped (stop : CallHalt r b tb off cd st)

/-- **Where one execution `r` of a call of `cpu::prove` comes to**, one of three: the statement's executor halts and the stack is in range (`CallEach`); it halts and the stack is too large, and a state of `r` is in `LateStop`; it fails, and a state of `r` is in `FaultStop`. -/
def CallAny [CallShape] [Host] (Block : Type) (r : Nat → MachineState) (kp : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) : Prop :=
  (∃ (ex : Execution x.prog) (Rp : ReplayFacts x.prog x.input ex), x.execution = .ok ex ∧ CallEach Block r kp b tb off cd S k ks ke H x Rp program bl) ∨
    (∃ (ex : Execution x.prog) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit), x.execution = .ok ex ∧ SerialRun x program m1 y es ∧ StackTooLarge Block program y es ∧
      ∃ n, LateStop Block r b tb off cd H x program y es (r n)) ∨
    ∃ pc f, x.execution = .error (pc, f) ∧ ∃ n, FaultStop Block r b tb off cd H x program (r n)

end

public section

variable [Host] {rt : Runtime} {T kp : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl Lw : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {H : BitVec 64 → Prop} {m0 : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {r : Nat → MachineState}

private theorem setup_on {s : MachineState} {n : Nat} (h : SetupStopOf (OrOff (TopoHere r rt tb m0) r) (OrOff (PoolHere r rt tb off m0) r) rt tb off s (r n)) : SetupStopOf (TopoHere r rt tb m0) (PoolHere r rt tb off m0) rt tb off s (r n) :=
  h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, h.1.on, h.2⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.1.on, h.2⟩

/-- **A call whose stack is too large, in one given execution.** -/
theorem call_late [CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `cd`, `execute_once` and `segments::run`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall rt T σ x program bl tb off H m0) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (h0 : r 0 = ⟨m0, Host.addrOf kp⟩)
    -- The statement's executor halts, with the facts on its replay, and the stack of the serial run is too large.
    {ex : Execution x.prog} (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es) (large : StackTooLarge Block program y es) :
    ∃ n, LateStop Block r (progCtx kp rt T σ m0) tb off cd H x program y es (r n) := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  have hlib := contracts_up B.contracts.1 (show rt.budget ≤ T - 1024 by omega)
  have hpc : Kraken.label! cpuProveLabel = Host.addrOf kp := hkp.label (j := 0) rfl
  have A := I.atProve hM kp
  have hs := publish_start I.pre I.shared I.apart hρ L.path
  have key := envLookup_once hvar hget hge hs B.contracts h1 h3
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 (hser.noted_nil hv hM hex)
  let Et := OrOff (TopoHere r rt tb m0) r
  let Ep := OrOff (PoolHere r rt tb off m0) r
  have hN : PoolUninit m0.dmem → SetupsEnd Et Ep rt tb off := setups_here hr B
  have once := once_mode (md := .alloc) (W := fun st ↦ AtStop st ∨ Et st ∨ Ep st) (Et := Et) (Ep := Ep) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) (Block := Block) hpl hks hkm c1 c2 c3 hs I.loaded hM hv hser
    B.contracts B.df key h1 h2 h3 ⟨m0, Host.addrOf kp⟩ hfit hN
  have go := publish_late_error_causes hasAlloc_alloc K L E B hkp hcw A hs once hlib.1 (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) fun P hP C hC ↦ runsProg_of_serial hv hM hser hex Rp hparts hP (hC _ _ _)
  rw [hpc] at go
  obtain ⟨n, -, h, hat⟩ := (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) go).along_trace hr h0
  replace hat : Runs Host.exe ⟨m0, Host.addrOf kp⟩ (r n) := by
    have h0 : Runs Host.exe ⟨m0, Host.addrOf kp⟩ ⟨m0, Host.addrOf kp⟩ := .refl _
    exact h0.trans hat
  refine ⟨n, ?_⟩
  have stop : ∀ {q}, q = r n → RunStop .alloc Et Ep AllocCause (Runs Host.exe ⟨m0, Host.addrOf kp⟩) (progCtx kp rt T σ m0) tb off cd q → CallHalt r (progCtx kp rt T σ m0) tb off cd (r n) := by
    rintro _ rfl h
    exact h.allocOnly.imp id (Or.imp setup_on fun ⟨m, Si, hm, σ, T, h⟩ ↦ ⟨m, Si, hm, σ, T, h.1.on, h.2⟩)
  rcases h with h | h | ⟨_, h1, h⟩ | h
  · exact absurd ((lateResult_iff hu).2 large) h.2
  · exact .late h
  · exact .stopped (stop rfl (.layout (hpc ▸ h1) h))
  rcases h.resolve_right fun hn ↦ hn hat with h | h | h
  · exact .stopped (stop rfl (.alloc (.inl h)))
  · exact .stopped (stop rfl (.setup h))
  · exact .stopped (stop rfl (.segment (h.map fun _ h ↦ h.1)))

/-- **A call on whose input the statement's executor fails, in one given execution.** -/
theorem call_fault [CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `cd`, `execute_once` and `segments::run`.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    -- The linked file.
    (L : BuildRunLink)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall rt T σ x program bl tb off H m0) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (h0 : r 0 = ⟨m0, Host.addrOf kp⟩)
    -- The statement's executor fails at `pc` with `f`.
    {pc : Nat} {f : Exec.Fault} (hx : x.execution = .error (pc, f)) :
    ∃ n, FaultStop Block r (progCtx kp rt T σ m0) tb off cd H x program (r n) := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show rt.budget ≤ T - 1024 by omega)
  have hpc : Kraken.label! cpuProveLabel = Host.addrOf kp := hkp.label (j := 0) rfl
  have A := I.atProve hM kp
  have hs := publish_start I.pre I.shared I.apart hρ L.path
  have key := envLookup_once hvar hget hge hs B.contracts h1 h3
  let Et := OrOff (TopoHere r rt tb m0) r
  let Ep := OrOff (PoolHere r rt tb off m0) r
  have hN : PoolUninit m0.dmem → SetupsEnd Et Ep rt tb off := setups_here hr B
  have fails (err : ExecError) (hf : RunFails x program err) (hal : x.FaultsWith err.fault.code err.pc) : ∃ n, FaultStop Block r (progCtx kp rt T σ m0) tb off cd H x program (r n) := by
    have go := publish_fault hkp hcw A hs (once_tied_fault_ends (Block := Block) hpl hks hkm c1 c2 c3 hs I.loaded hM hv hf B.contracts B.df key h1 h2 h3 hfit ⟨m0, Host.addrOf kp⟩ hN) hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) (by show 1024 ≤ T; omega)
    rw [hpc] at go
    obtain ⟨n, -, h, -⟩ := (untie (.refl _) (go.mono fun _ h ↦ h.symm)).along_trace hr h0
    exact ⟨n, h.elim (fun h ↦ .stopped (h.imp_right fun h ↦ .inl (setup_on h))) (.fault (b := progCtx kp rt T σ m0) hf hal)⟩
  rcases faultRun_of_fails hv hM hx with ⟨m1, y, es, hser, hne, hR⟩ | hb | ⟨m1, err, hf, hal, -⟩
  · have hu : (serialExec (Block := Block) program y es).unconstrainedReads ≠ [] := fun h ↦ hne (Array.toList_eq_nil_iff.1 h)
    have go := publish_unwritten K B hkp hcw A hs (once_mode (md := .alloc) (W := fun st ↦ AtStop st ∨ Et st ∨ Ep st) (Et := Et) (Ep := Ep) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) (Block := Block) hpl hks hkm c1 c2 c3 hs
      I.loaded hM hv hser B.contracts B.df key h1 h2 h3 ⟨m0, Host.addrOf kp⟩ hfit hN) hlib.1 (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) hu
    rw [hpc] at go
    obtain ⟨n, -, h, -⟩ := (untie (.refl _) (go.mono fun _ h ↦ h.symm)).along_trace hr h0
    exact ⟨n, h.elim (fun h ↦ .stopped (h.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl (setup_on h))) .inl)) (.noted (b := progCtx kp rt T σ m0) hser hne hR)⟩
  · have hF := execution_of_frame hv (hb.trans_eq (mainFrame_onePlan hv hM))
    exact fails ⟨0, .outOfMemory⟩ (.inr ⟨hb, rfl⟩) ⟨by decide, by decide, .inl ⟨0, .outOfMemory, hF, rfl, rfl⟩⟩
  · exact fails err (.inl ⟨m1, hf⟩) hal

/-- **One call of `cpu::prove` for any valid input in one given execution.** -/
theorem call_any [CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `cd`, and the executor's three functions.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's. `Lw`: the blocks that the witness's vectors own.
    (I : ProgramCall rt T σ x program bl tb off H m0) (hM : StartProgram x program) (hpre : ProverX64V3Clmul.Shim.CpuProvePreGot (owned Lw) rt T σ x program bl x.rho m0)
    (hin : InputsOff (owned Lw) H (fun _ ↦ False) T σ program bl m0) (hLw : ∀ c ∈ Lw, c ∈ σ.live) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (h0 : r 0 = ⟨m0, Host.addrOf kp⟩)
    -- The facts on the replay of a run that halts.
    (hRp : ∀ {ex}, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    CallAny Block r kp (progCtx kp rt T σ m0) tb off cd S k ks ke H x program bl := by
  unfold CallAny
  cases hx : x.execution with
  | error e => exact .inr (.inr ⟨e.1, e.2, rfl, call_fault hfit hl hm hkp hcd hpl hks L B hge h1 h2 h3 I hM hv hρ hr h0 hx⟩)
  | ok ex =>
    obtain ⟨Rp, hparts⟩ := hRp hx
    obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv hM hx
    by_cases large : StackTooLarge Block program y es
    · exact .inr (.inl ⟨ex, m1, y, es, rfl, hser, large, call_late hfit hl hm hkp hcd hpl hks L E B hge h1 h2 h3 I hM hv hρ hr h0 hx Rp hparts hser large⟩)
    exact .inl ⟨ex, Rp, rfl, call_each hfit hl hm hkp hcd hpl hks hke L E B hge h1 h2 h3 I hM hpre hin hLw hv hρ hr h0 hx Rp hparts hser large⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_late
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_fault
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_any
