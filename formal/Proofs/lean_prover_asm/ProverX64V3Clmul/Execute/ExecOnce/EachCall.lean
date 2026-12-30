module

public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverX64V3Clmul.Execute.ExecOnce.RowsTrace
public import ProverX64V3Clmul.Execute.ExecOnce.StepsCut
public import ProverX64V3Clmul.Runtime.MetAt
public import ProverX64V3Clmul.Shim.StartK.StartAt
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import ProverAsm.Heavy

/-!
# One call of Prove, on each given execution of it (x86-64)

`prove_call_closed` says of the machine: each run comes to a state to which some path has `CallEndClosed`. Here one modeled execution `t'` is given first (`Trace`: from a state that can step, the next state is one of its next states), and all is said of its own states.

- **`prove_call_trace`**: for any valid input there is a place `n` up to which `CallEndClosed` holds of the states of `t'` (`Met`), or which is in `Refused`;
- `prove_run_causes_trace`: the same with `RunOut`, for an input on which the statement's executor halts, with any ends of the setups and any causes of a stop in `layout_of`;
- **`CallStands`**: what this gives a reader, at one place `n` of `t'`: Prove has returned with an error that the statement allows; or `t'` is at the commitment's entry (2658), and its own states up to `n` have all steps of the run in their order (`CallBuilt`); or it is at a listed stop. Each case has its own evidence;
- `CallBuilt.visited`: the places of `t'` that the second case has, from `start`'s return to 2656. So an execution that comes to 2658 in another way does not have that case;
- **`prove_call_stands`**: each execution is in one of these cases, or has a place in `Refused`;
- `startOnTrace_calls`: `Refused` from the contracts of the single calls of the five functions that ask for random bytes (`HrkCallsOn`): the system refused a request (`StartRefusedAt`), or it is asked again for ever (`StartEndlessAt`), or a request has no return (`StartBlockedAt`).

**Not said.** That a call returns a proof: nothing is said after 2658. That only one case holds, or that an execution exists. That no earlier state is at the same address: a callee's contract says where the call ends, and not which addresses it runs through. A stop inside a setup, in `layout_of` or inside `segments::run` names its call by a possible run of the machine to that state. `StartEndlessAt` does not say that the requests are of this call: it can hold for an execution that has returned from it and calls again on the same stack.

**Open**: `StartOnTrace`, and the premises of `prove_call_closed` but the contract of `start`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassHead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.DispKit (CanEach Met Names Runs SetupsEnd Trace Trace.met Visits eventually_runsBy namedLeg)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt start_of_leaf leafLater_on randomPlaced_of_list)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)
open scoped List

@[expose] public section

/-- **The run of a call of Prove from `b` up to the commitment's entry, on the list `L` of states, where `f` is the state at that entry** (2658). The statement's executor halts. Each step is in `L`, in this order: Prove's entry, `start`'s return `r`, the call of `cpu::prove` at `m0`,
the first call of `execute_once` at `m`, its call `c` of `segments::run`, and all steps from there (`steps`: each pass, the return, the second call if there is one, `prove_execution`'s entry, 69, 118, 1856, 2009, the six fills, 2656 and 2658). `passes`: no pass of the model's run is
left out. `ready`: after these first states come `prove_execution`'s entry, 118, 1856, 2656 and `f`, and `f` has all that the commitment gets. -/
inductive CallBuilt [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input) (f : MachineState) (L : List MachineState) : Prop
  | mk {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {r : MachineState} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow}
      {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} {c : SegRun.Top.Ctx}
      (rate : x.RateOk) (halts : x.execution = .ok ex)
      (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L)
      (started : StartReturned callRepr b tb x r) (at_ : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0)
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (fits : ¬ StackTooLarge Block program y es) (call : RunCall b.rt tb off S ks x program m c)
      (steps : HeadsOnOf namedLeg true (fun _ ↦ False) off (ReturnedWhole AtStop False (sharedMem tb M t) Block PagesOf b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L) L c
        ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]))
      (passes : ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st)
      (ready : CommitReadyOn Block b (sharedMem tb M t) tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0
        ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]) L f)

/-- **Where the execution `t'` of a call of Prove from `b` stands**, at its place `n`. Each case has its own evidence. -/
inductive CallStands [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input) (t' : Nat → MachineState) (n : Nat) : Prop
  /-- Prove has returned with an error that the statement allows (`CallStatus`), to its return address, with RSP and the saved registers, and the process is ready for a later call if the caller does its part (`ErrorBack`). -/
  | returned (back : ErrorBack b tb off M t x (t' n))
  /-- The same for an error that Prove finds before `cpu::prove`'s call (`EarlyBack`): the status is `ALLOC_FAILED` (4), with no word on what caused it, or the rate is not one of the statement's and the status is 16. -/
  | refused (back : EarlyBack (Block := Block) noRun b tb off M x (t' n))
      (status : ProverAsm.Statement.status (t' n).data = 4 ∨ ¬ x.RateOk ∧ ProverAsm.Statement.status (t' n).data = 16 ∧ ProverAsm.Statement.OutputWritten (t' n).data.dmem b.outp 0 0)
  /-- The execution is at the commitment's entry, and its own states up to there have all steps of the run in their order (`CallBuilt`, `Met`). -/
  | commit (built : Met t' (CallBuilt Block b tb off cd S k ks ke M t x (t' n)) n)
  /-- The execution is at a listed stop (`CallStop`): a failed allocation; a stop inside a setup or in `layout_of`, by a possible run to it; or an entry where `segments::run` can stop, with no tie to a call of it. -/
  | stopped (stop : CallStop b tb off cd S (t' n))
  /-- The execution is at a stop inside a call of `segments::run`, of a call of `cpu::prove` at `m`. Both calls are of a possible run to that state. -/
  | segment {σ : RtState} {m : MachineData} (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! cpuProveLabel⟩)
      (stop : SegStopLanes AtStop (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (t' n))

end

public section

/-- Each named state is one of the execution, at a place up to `n`. -/
private theorem named_at {t : Nat → MachineState} {q : MachineState} {n : Nat} {L : List MachineState} (h : Names (t 0 :: ProverX64V3Clmul.DispKit.states t 0 n) L) (hq : q ∈ L) : ∃ i ≤ n, t i = q := by
  have : q ∈ t 0 :: ProverX64V3Clmul.DispKit.states t 0 n := by
    generalize t 0 :: ProverX64V3Clmul.DispKit.states t 0 n = T at h
    induction h with
    | nil => cases hq
    | cons a _ ih => exact (List.mem_cons.1 hq).elim (fun e ↦ e ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (ih h)
    | again _ ih => exact (List.mem_cons.1 hq).elim (fun e ↦ e ▸ List.mem_cons_self) ih
  rcases List.mem_cons.1 this with h | h
  · exact ⟨0, Nat.zero_le _, h.symm⟩
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 h
    exact ⟨i, by have := (List.mem_range'_1.1 hi).2; omega, e⟩

variable [Host] {t' : Nat → MachineState} {Refused : Nat → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k0 ks ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr}
  {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`start`'s contract on the execution `t'`, from the contracts of the single calls that ask for random bytes**: they may refuse, ask for the same call again for ever, or have no return. `hmask`: the bytes of the path's constant at Prove's entry. -/
theorem startOnTrace_calls {So : Nat} {V : Hrk.Seen} {eno : BitVec 64} (hl : ListPlaced) (B : ProveLibrary b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (ht : Trace t') (hL : HrkCallsOn t' b.rt b.rt.budget eno V)
    (himg : CallImage proveImageAll b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hmask : PathMaskAt b.m0.dmem) :
    StartOnTrace t' (fun k ↦ StartRefusedAt b V eno t' k ∨ StartEndlessAt b eno t' k ∨ StartBlockedAt b t' k) shimRepr b tb x R :=
  fun _ hR hA m hat hpre K ↦ .done _ (start_of_leaf hl B hT0 himg hmask ht (fun k _ h ↦ hA k h) hat (fun a _ hs ↦ leafLater_on (randomPlaced_of_list hl) hL ht
    (fun i k mh h1 h2 h3 ↦ hR k (.inl ⟨a, i, m, mh, h1, h2, hs, hat, h3⟩)) (fun i mh h1 h2 ↦ hR i (.inr (.inl ⟨a, m, mh, h1, hs, hat, h2⟩))) fun i k mh h1 h2 ↦ hR k (.inr (.inr ⟨a, i, m, mh, h1, let ⟨_, _, _, _, _, h, _⟩ := h2; h, hs, hat, h2⟩))) hpre K)

/-- **`CallBuilt` ends at its last state**: the steps hold on each list that has the part up to `f`. -/
theorem CallEndClosed.built_cut [CallShape] {L : List MachineState} (hv : ProverAsm.Statement.ValidInput x) (h : CallEndClosed Block b tb off cd S k0 ks ke M t x L) :
    (∃ A f, A ++ [f] <+ L ∧ ∀ L', A ++ [f] <+ L' → CallBuilt Block b tb off cd S k0 ks ke M t x f L') ∨
    ∃ f ∈ L, ErrorBack b tb off M t x f ∨ (EarlyBack (Block := Block) noRun b tb off M x f ∧
      (ProverAsm.Statement.status f.data = 4 ∨ ¬ x.RateOk ∧ ProverAsm.Statement.status f.data = 16 ∧ ProverAsm.Statement.OutputWritten f.data.dmem b.outp 0 0)) ∨ CallStop b tb off cd S f ∨
      ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! cpuProveLabel⟩ ∧ SegStopLanes AtStop (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ f := by
  cases h with
  | returned mem back => exact .inr ⟨_, mem, .inl back⟩
  | refused mem back status => exact .inr ⟨_, mem, .inr (.inl ⟨back, status⟩)⟩
  | stopped mem stop => exact .inr ⟨_, mem, .inr (.inr (.inl stop))⟩
  | segment mem called stop => exact .inr ⟨_, mem, .inr (.inr (.inr ⟨_, _, called, stop⟩))⟩
  | built rate halts _ started at_ made serial fits call steps _ _ =>
    obtain ⟨_, f, h1, h2, ⟨A, rfl⟩, h3, h4⟩ := steps_cut steps hv made serial
    exact .inl ⟨A, f, h2, fun L' hL ↦ .mk rate halts (h1.trans hL) started at_ made serial fits call (h4 L' hL) (fun _ _ hp ↦ HeadsOnOf.pass (h4 L' hL) hp) (h3.grow hL)⟩

/-- **The execution at the end of `CallEndClosed`.** -/
theorem CallEndClosed.stands [CallShape] {n : Nat} (hv : ProverAsm.Statement.ValidInput x) (h : Met t' (CallEndClosed Block b tb off cd S k0 ks ke M t x) n) : ∃ i ≤ n, CallStands Block b tb off cd S k0 ks ke M t x t' i := by
  obtain ⟨h1, L, hL, h⟩ := h
  rcases h.built_cut hv with hc | ⟨f, hf, h⟩
  · obtain ⟨i, hi, h⟩ := Met.cut (P := fun L ↦ ∃ A f, A ++ [f] <+ L ∧ ∀ L', A ++ [f] <+ L' → CallBuilt Block b tb off cd S k0 ks ke M t x f L') ⟨h1, L, hL, hc⟩ fun _ h ↦ h
    exact ⟨i, hi, .commit h⟩
  · obtain ⟨i, hi, rfl⟩ := named_at hL hf
    refine ⟨i, hi, ?_⟩
    rcases h with h | ⟨h, h'⟩ | h | ⟨σ, m, h, h'⟩
    · exact .returned h
    · exact .refused h h'
    · exact .stopped h
    · exact .segment h h'

/-- **An execution at the commitment's entry with the evidence of `CallStands.commit` is at 2658, and has been at each of these before, in this order**: `start`'s return, the call of `cpu::prove`, the first call of `execute_once`, its call of `segments::run`, `prove_execution`'s entry, 118 and 2656. -/
theorem CallBuilt.visited [CallShape] {n : Nat} (h : Met t' (CallBuilt Block b tb off cd S k0 ks ke M t x (t' n)) n) :
    (∃ ex, x.execution = .ok ex) ∧ (t' n).pc = Host.addrOf (cd + 2658) ∧ ∃ i1 i2 i3 i4 i5 i6 i7, i1 ≤ i2 ∧ i2 ≤ i3 ∧ i3 ≤ i4 ∧ i4 ≤ i5 ∧ i5 ≤ i6 ∧ i6 ≤ i7 ∧ i7 ≤ n ∧ StartReturned callRepr b tb x (t' i1) ∧
      (t' i2).pc = Kraken.label! cpuProveLabel ∧ (t' i3).pc = Kraken.label! executeOnceLabel ∧ (∃ program m c, RunCall b.rt tb off S ks x program m c ∧ t' i4 = ⟨c.m0, Host.addrOf c.k⟩) ∧
      (t' i5).pc = Host.addrOf cd ∧ (t' i6).pc = Host.addrOf (cd + 118) ∧ (t' i7).pc = Host.addrOf (cd + 2656) := by
  obtain ⟨-, L, hL, h⟩ := h
  obtain @⟨ex, _, r, program, _, _, _, _, _, m0, m, c, -, halts, -, started, -, -, -, -, call, -, -, P, C, mx, σ1, M', hold, a, m2, w, e, hp, -, -, -, -, -, -, he, -, _, _, _, _, _, _, hc⟩ := h
  obtain ⟨_, -, -, i1, -, hr, i2, h2, e2, i3, h3, e3, i4, h4, e4, i5, h5, e5, i6, h6, e6, i6', h6', -, i7, h7, e7, i8, h8, e8, h9⟩ := Names.visits hL (by simpa using hp)
  subst hr
  have h9 : i8 ≤ 0 + n := h9
  exact ⟨⟨_, halts⟩, hc.pc, i1, i2, i3, i4, i5, i6, i7, h2, h3, h4, h5, h6, by omega, by omega, started, by rw [e2], by rw [e3], ⟨program, m, c, call, e4⟩, by rw [e5], by rw [e6], e7 ▸ he⟩

/-- **The run from `start`'s return, on an execution that has it** at its place `i`: a place up to which `RunOut` holds of the execution's own states. No premise is on `start`. -/
theorem run_met_of_started {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} {ex : Execution x.prog} {i : Nat}
    (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `t'` is one execution from Prove's entry, and at `i` it is at `start`'s return.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hr : StartReturned shimRepr b tb x (t' i)) :
    ∃ n, Met t' (RunOut md W Et Ep Lc C₀ b tb off cd S k0 ks ke M t x Rp) n := by
  have hcell := I.cellEq
  subst hcell
  have hc := run_passes_of_started_in (μ := .each) hLc (C₀ := C₀) (Sp := AllocAbort) hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr
  rw [← h0] at hc
  obtain ⟨n, h⟩ := CanEach.met hc ht
  refine ⟨n, h.mono fun l hl h ↦ ?_⟩
  rw [h0] at hl h ⊢
  exact runOut_of_passes hl hv hex h B

/-- **`prove_run_causes` on each execution, where the system may refuse random bytes**: a place up to which `RunOut` holds of the execution's own states, or a place in `Refused`. -/
theorem prove_run_causes_trace {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} {ex : Execution x.prog}
    (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract on `t'`, at each state that `AtStart` allows. It allows a refusal.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R) :
     ∃ n, Met t' (RunOut md W Et Ep Lc C₀ b tb off cd S k0 ks ke M t x Rp) n ∨ Refused n := by
  have := entry_on_trace (G := fun _ ↦ ∃ n, Met t' (RunOut md W Et Ep Lc C₀ b tb off cd S k0 ks ke M t x Rp) n ∨ Refused n) hp L I ht h0 hstart (fun n h ↦ ⟨n, .inr h⟩) (fun i h ↦ ?_) fun r hr _ ↦ .done _ fun i _ hi ↦
    ⟨i, Nat.le_refl _, (run_met_of_started hLc hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts ht h0 (hi ▸ hr)).imp fun _ ↦ .inl⟩
  · exact this.elim fun _ h ↦ h
  · -- a failed allocation of `start`
    obtain ⟨n, h⟩ := ht.met (Q := AllocAbort) (P := fun L ↦ ∃ q, [t' 0, q] <+ L ∧ AllocAbort q) h fun L q h hL ↦ ⟨q, hL, h⟩
    refine ⟨n, .inl (h.mono fun l hl ⟨q, h1, h2⟩ ↦ ?_)⟩
    rw [h0] at hl h1 ⊢
    exact runOut_of_passes hl hv hex ⟨q, h1, .inl h2⟩ B

/-- **One call of Prove, for any valid input, on each execution of it**: a place up to which `CallEndClosed` holds of the execution's own states, or a place in `Refused`. -/
theorem prove_call_trace
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract on `t'`, at each state that `AtStart` allows. It allows a refusal.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ n, Met t' (CallEndClosed Block b tb off cd S k0 ks ke M t x) n ∨ Refused n := by
  -- an end at one state of the execution
  have one {Q : MachineState → Prop} (hP : ∀ L q, Q q → q ∈ L → CallEndClosed Block b tb off cd S k0 ks ke M t x L) {i : Nat} (h : Q (t' i)) : ∃ n, Met t' (CallEndClosed Block b tb off cd S k0 ks ke M t x) n ∨ Refused n :=
    (ht.met h fun L q hq hL ↦ hP L q hq (hL.subset (by simp))).imp fun _ ↦ .inl
  have := entry_on_trace (G := fun _ ↦ ∃ n, Met t' (CallEndClosed Block b tb off cd S k0 ks ke M t x) n ∨ Refused n) hp L I ht h0 hstart (fun n h ↦ ⟨n, .inr h⟩)
    (fun _ h ↦ one (Q := AllocAbort) (fun _ _ h hq ↦ .stopped hq (.abort h)) h) fun r hr hs ↦ .done _ fun i _ hi ↦ ⟨i, Nat.le_refl _, ?_⟩
  · exact this.elim fun _ h ↦ h
  subst hi
  have hcell := I.cellEq
  subst hcell
  -- from `start`'s return on
  have call := eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (call_of_started (C₀ := noRun (Block := Block)) hl hp hlk hxo B I hMx hr)
  -- what each run from here comes to, this execution comes to
  have fin {Q : MachineState → Prop} (h : Eventually (step1 Host.exe) Q (t' i)) (hP : ∀ L q, Q q → q ∈ L → CallEndClosed Block b tb off cd S k0 ks ke M t x L) :
      ∃ n, Met t' (CallEndClosed Block b tb off cd S k0 ks ke M t x) n ∨ Refused n := (h.along_trace ht rfl).elim fun _ h ↦ one hP h.2
  by_cases hρ : x.RateOk
  swap
  · exact fin (call.bind fun _ h ↦ rate_of_known hl hm hp hcd L.path hxo B I hρ h.1) fun _ _ h hq ↦ h.elim (.returned hq) fun h ↦ (callEnds_early (Ln := True) I hv hrate hq h).1 trivial
  rcases hx : x.execution with ⟨pc, f⟩ | ex
  · exact fin (call.bind fun _ h ↦ fault_of_known (Ln := True) hl hm hp hcd L hxo B hge h1 h2 h3 I hv hρ hx h.1 (hs.trans (h.2.mono fun _ h ↦ h.elim))) fun _ _ h hq ↦ (callEnds_of_fault I hv hrate hρ hx hq h).1 trivial
  · obtain ⟨Rp, hparts⟩ := hrep ex hx
    obtain ⟨n, h⟩ := run_met_of_started (C₀ := noRun (Block := Block)) (md := .any) hasAlloc_cause trivial (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hx Rp hparts
      ht h0 hr
    exact ⟨n, .inl (h.mono fun _ _ h ↦ (callEnds_of_run I hv hrate hρ hx hparts h).1 trivial)⟩

/-- **Each execution of one call of Prove stands** in a case of `CallStands` at one of its places, or it has a place in `Refused`. -/
theorem prove_call_stands
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract on `t'`, at each state that `AtStart` allows. It allows a refusal.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ n, CallStands Block b tb off cd S k0 ks ke M t x t' n ∨ Refused n := by
  obtain ⟨n, h | h⟩ := prove_call_trace (Block := Block) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate ht h0 hstart hrep
  · obtain ⟨i, -, h⟩ := CallEndClosed.stands hv h
    exact ⟨i, .inl h⟩
  · exact ⟨n, .inr h⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.startOnTrace_calls
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallEndClosed.stands
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallBuilt.visited
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_causes_trace
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_trace
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_stands
