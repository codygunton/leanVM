module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
import ProverAsm.Contract.Prove.StartedEnds
import ProverAsm.Contract.Prove.Handoff.LateUnwritten
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultNarrow
import ProverX64V3Clmul.Execute.ExecOnce.OnceNarrow
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import all ProverAsm.Contract.Prove.HoldStarted
import all ProverAsm.Contract.Prove.LoadedImage
import all ProverAsm.Contract.Prove.FirstCall
import all ProverX64V3Clmul.Execute.ExecOnce.FaultProve
import ProverAsm.Heavy

/-!
# One call of Prove, for any valid input whose hints look at few cells: which stops are left (x86-64)

**`prove_call_allocOnly`**: `prove_call_closed` with a premise more, `eventsFit x.adv = true`: no instruction's hints look at more than `2 ^ 30 - 8` cells. It is a fact of the advice, so it makes sense for an input that fails too. Each path ends in (`CallEndAlloc`):

- a return with a status that the statement allows (`returned`, `refused`);
- all ordered steps to 2658 (`built`);
- `stopped`: a state at the entry of a failed allocation (`AllocAbort`), or at an end inside a call of the setup of `TOPOLOGY` or `POOL` (a named end of its contract) (`CallStopAlloc`).

No end is at `resume_unwind`, none is a capacity overflow in the text of an error, and none is a stop "inside `segments::run`" without a cause. `CallEndAlloc.closed`: these ends give those of `prove_call_closed`.

`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.
Limit: the contract of `start` (`hstart`) is a premise. It excludes a refused request for random bytes; coverage of a real process is not established.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back afterProve_ended)
open ProverAsm.Statement (OutRegion)
open ProverX64V3Clmul.Shim.StartK (startWrites keysCell)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

open ProverAsm.Model.Execute (ExecError)
open ProverAsm.Statement (faultStatus)

open ProverAsm.Model.Trace (RowSet record)
open ProverX64V3Clmul.DispKit (Steps runs_steps namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassHead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (faultStatus)
open ProverX64V3Clmul.DispKit (Runs RunsBy Steps eventually_runsBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Runtime (holeRt)

@[expose] public section

/-- **The stops of a call of Prove from `b`**: at the entry of a failed allocation, or at an end inside a call of the setup of `TOPOLOGY` or `POOL` (a named end of its contract), in `execute_once` or in the build. -/
def CallStopAlloc [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (st : MachineState) : Prop :=
  AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨
    ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ PoolStopInOf (PoolStops b tb off) (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ st

/-- **What a call of Prove from `b` came to**, on the list `L` of all states of its run from the entry. As `CallEndClosed`, but for the stops (`CallStopAlloc`). -/
inductive CallEndAlloc [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input)
    (L : List MachineState) : Prop
  | returned {st : MachineState} (mem : st ∈ L) (back : ErrorBack b tb off M t x st)
  | refused {st : MachineState} (mem : st ∈ L) (back : EarlyBack (Block := Block) noRun b tb off M x st)
      (status : ProverAsm.Statement.status st.data = 4 ∨ ¬ x.RateOk ∧ ProverAsm.Statement.status st.data = 16 ∧ ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 0)
  | built {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {r : MachineState} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow}
      {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} {c : SegRun.Top.Ctx}
      (rate : x.RateOk) (halts : x.execution = .ok ex)
      (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L)
      (started : StartReturned shimRepr b tb x r) (at_ : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0)
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (fits : ¬ StackTooLarge Block program y es) (call : RunCall b.rt tb off S ks x program m c)
      (steps : HeadsOnOf namedLeg true (fun _ ↦ False) off (ReturnedWhole (PoolStops b tb off) False (sharedMem tb M t) Block PagesOf b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L) L c
        ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]))
      (passes : ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st)
      (ready : ∃ f ∈ L, CommitReady Block b (sharedMem tb M t) tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0 f)
  | stopped {st : MachineState} (mem : st ∈ L) (stop : CallStopAlloc b tb off cd st)

end

public section

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr}
  {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog} {pc : Nat} {f : Exec.Fault} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **The ends of `CallEndClosed`**, with fewer stops. -/
theorem CallEndAlloc.closed {L : List MachineState} (h : CallEndAlloc Block b tb off cd S k ks ke M t x L) : CallEndClosed Block b tb off cd S k ks ke M t x L := by
  cases h with
  | returned mem back => exact .returned mem back
  | refused mem back status => exact .refused mem back status
  | built rate halts path started at_ made serial fits call steps passes ready => exact .built rate halts path started at_ made serial fits call steps passes ready
  | stopped mem stop => exact .stopped mem (stop.elim .abort fun h ↦ h.elim .setup fun ⟨_, _, h1, h2⟩ ↦ .run (.pool h1 h2))

/-- **What each end says**: a return that the statement allows (`ProveOutcome`), a state at 2658, or a stop. -/
theorem CallEndAlloc.outcome {L : List MachineState} (h : CallEndAlloc Block b tb off cd S k ks ke M t x L) :
    (∃ st ∈ L, st.pc = retOf b.m0 ∧ ProverAsm.Statement.ProveOutcome x b.outp b.buf b.cap st.data.dmem (ProverAsm.Statement.status st.data)) ∨ (∃ f ∈ L, f.pc = Host.addrOf (cd + 2658)) ∨
      ∃ st ∈ L, CallStopAlloc b tb off cd st := by
  cases h with
  | returned mem back => exact .inl ⟨_, mem, back.pc, back.status.outcome⟩
  | refused mem back status =>
    exact .inl ⟨_, mem, back.ret.1, status.elim (fun h ↦ .inr (.inr (.inl h))) fun ⟨h1, h2, h3⟩ ↦ .inr (.inr (.inr (.inl ⟨h2, h1, h3⟩)))⟩
  | built _ _ _ _ _ _ _ _ _ _ _ ready =>
    obtain ⟨f, hf, _, _, _, _, _, _, _, _, -, -, -, -, _, _, _, _, _, _, h⟩ := ready
    exact .inr (.inl ⟨f, hf, h.pc⟩)
  | stopped mem stop => exact .inr (.inr ⟨_, mem, stop⟩)

/-- **`prove_fault_allocOnly` from `cpu::prove`'s call on**, or from an end before it, on a run from Prove's entry. It has no premise on `start`. -/
theorem fault_allocOnly_of_known {pc : Nat} {f : Exec.Fault}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor fails at `pc` with `f`.
    (hx' : x.execution = .error (pc, f))
    -- `cpu::prove`'s call, or an end before it, on a run from Prove's entry
    {st : MachineState} (h : (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st)
    (hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) :
    Eventually (step1 Host.exe) (fun st ↦ ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) st := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain rfl := I.cellEq
  rcases h with h | ⟨hpc, σ, program, bl, A, a7, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, -, hfr⟩
  · exact .done _ (.inr (h.imp_right .inl))
  have hs := publish_start A.pre A.shared a7 hρ L.path
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  -- a run that fails
  have closed (err : ExecError) (hf : RunFails x program err) (hal : x.FaultsWith err.fault.code err.pc) (hex : ¬ x.ReadsUnwritten → faultStatus f = some err.fault.code ∧ err.pc = pc) :
      Eventually (step1 Host.exe) (fun st ↦ ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
    have once := once_tied_fault_narrow (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hf B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 hfit ⟨b.m0, Host.addrOf b.k⟩
    have hcpu := publish_fault hcp hcw A hs once hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
    have hret := fault_from_call I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
      (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr A hld a9
      hcpu
    refine (untie (G := fun st ↦ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
      (P := fun st ↦ ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) hr (hret.mono fun st h ↦ ?_)).mono fun _ hx ↦ hx.1.elim (fun h ↦ .inr (.inr h)) id
    rcases h with ⟨ret, ⟨status, written⟩, σe, M', t', k3⟩ | h
    · refine .inr (.inl ⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, ?_, _, _, _, k3, k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2⟩)
      by_cases hr : x.ReadsUnwritten
      · exact .after hρ hr (by rw [status]; exact ⟨hal.1, hal.2.1⟩) written
      · obtain ⟨g1, rfl⟩ := hex hr
        exact .fault hρ hx' g1 status written
    · exact .inl h
  rcases faultRun_of_fails hv A.made hx' with ⟨m1, y, es, hser, hne, hR⟩ | hl | ⟨m1, err, hf, hal, hex⟩
  · -- the run halts, with a noted read
    have hu : (serialExec (Block := Block) program y es).unconstrainedReads ≠ [] := fun h ↦ hne (Array.toList_eq_nil_iff.1 h)
    have once := once_inside_of (W := StopFrom b tb off) (G := fun st ↦ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
      (fun _ h ↦ h.elim (fun h ↦ .inl (.stop (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1))) (·.ends))
      (once_tied_narrow (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 hfit ⟨b.m0, Host.addrOf b.k⟩)
    have hcpu := publish_unwritten K.head B hcp hcw A hs once hlib.1 (by omega) hu
    have hret := late_from_call I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
      (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr A hs hld a9
      hcpu
    refine (untie (G := fun st ↦ (AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∧
        InOnceOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
          (fun p ↦ callMine b.S m p ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st) (P := fun st ↦ ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
      hr (hret.mono fun st h ↦ ?_)).mono fun _ hx ↦ hx.1.elim (fun h ↦ .inr (.inr h.1)) id
    rcases h with ⟨-, ret, ⟨k4, k5⟩, σe, M', t', k3⟩ | h
    · have h17 : ProverAsm.Statement.status st.data = 17 := k4.elim (·.2) fun h ↦ absurd h.1 hu
      exact .inr (.inl ⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, .unwritten hρ hR h17 k5, _, _, _, k3, k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2⟩)
    · exact .inl h
  · -- the main frame is too large
    have hF := execution_of_frame hv (hl.trans_eq (mainFrame_onePlan hv A.made))
    rw [hx'] at hF
    cases hF
    exact closed ⟨0, .outOfMemory⟩ (.inr ⟨hl, rfl⟩) ⟨by decide, by decide, .inl ⟨0, .outOfMemory, hx', rfl, rfl⟩⟩ fun _ ↦ ⟨rfl, rfl⟩
  · -- the run fails
    exact closed err (.inl ⟨m1, hf⟩) hal hex

/-- **`prove_fault_closed` for hints that look at few cells** (`hfit`): Prove returns with the error, or before `cpu::prove`'s call; or the run is at the entry of a failed allocation, or inside a setup. -/
theorem prove_fault_allocOnly {pc : Nat} {f : Exec.Fault}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx' : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain rfl := I.cellEq
  exact (prove_to_call (C₀ := C₀) hl hp L.path hlk hxo B I hMx hstart).bind fun _ ⟨h, hr⟩ ↦ fault_allocOnly_of_known hfit hl hm hp hcd L hxo B hge h1 h2 h3 I hv hρ hx' h hr

/-- **`prove_call_closed` for hints that look at few cells** (`hfit`), with the ends `CallEndAlloc`.
`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.
Limit: `hstart` excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_call_allocOnly
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ CallEndAlloc Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  have hbuf : ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) := fun ⟨h1, h2⟩ ↦ (I.hyp.output.2.2.2.2 h1).1 (BitVec.eq_of_toNat_eq h2)
  -- an end at one state is an end on the path to it
  have path : ∀ {P : MachineState → Prop}, Eventually (step1 Host.exe) P ⟨b.m0, Host.addrOf b.k⟩ → (∀ st l, st ∈ l → P st → CallEndAlloc Block b tb off cd S k ks ke M t x l) →
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ CallEndAlloc Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := fun h f ↦
    (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun st ⟨h, hr⟩ ↦ by
      obtain ⟨l, hl⟩ := runs_steps hr
      exact ⟨_, hl, f _ _ (by simp) h⟩
  have early : ∀ {st : MachineState} {l : List MachineState}, st ∈ l → EarlyBack (Block := Block) noRun b tb off M x st → CallEndAlloc Block b tb off cd S k ks ke M t x l := fun hm h ↦
    .refused hm h (noRun_status hv hrate hbuf h.ret.2.2.2.2.1)
  by_cases hρ : x.RateOk
  swap
  · exact path (prove_rate (C₀ := noRun) hl hm hp hcd L.path hlk hxo B I hMx hstart hρ) fun st l hm h ↦ h.elim (.returned hm) fun h ↦ h.elim (early hm) fun h ↦ .stopped hm (.inl h)
  rcases hx : x.execution with ⟨pc, f⟩ | ex
  · -- the statement's executor fails
    refine path (prove_fault_allocOnly (C₀ := noRun (Block := Block)) hfit hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx) fun st l hm h ↦ ?_
    rcases h with h | h | h | h
    · exact .returned hm h
    · exact early hm h
    · exact .stopped hm (.inl h)
    · exact .stopped hm (.inr (.inl h))
  · -- it halts
    obtain ⟨Rp, hparts⟩ := hrep ex hx
    refine (prove_run_causes (C₀ := noRun (Block := Block)) (md := .alloc) hasAlloc_alloc hfit StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨b.m0, Host.addrOf b.k⟩))) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx Rp hparts).mono fun st ⟨l, hs, h⟩ ↦ ⟨l, hs, ?_⟩
    have last : ∀ {l' L' : List MachineState} {q : MachineState}, l' ++ [q] <+ L' → q ∈ L' := fun h ↦ h.subset (List.mem_append_right _ (List.mem_singleton_self _))
    cases h with
    | refused path _ back => exact early (last path) back
    | late path _ _ made serial back =>
      have ret := back.ret
      exact .returned (last path) ⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, .stack hρ hx (back.large.proof_none hv made serial hx Rp hparts) back.status back.output, back.state⟩
    | built path started at_ made serial fits call steps passes ready => exact .built hρ hx path started at_ made serial fits call steps passes ready
    | stopped mem stop _ _ _ => exact .stopped mem stop.allocOnly

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallEndAlloc.closed
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallEndAlloc.outcome
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_allocOnly
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_allocOnly
