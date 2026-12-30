module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunLimit
public import ProverX64V3Clmul.Execute.ExecOnce.CommitReadyOn
import ProverAsm.Heavy

/-!
# A later call of Prove, in a process whose pool is set up (x86-64)

The first call of a process detects the processors (`TOPOLOGY`) and makes the threads (`POOL`). Each of these setups can stop in ways that a call does not have otherwise. If `POOL` is set up at Prove's entry, no state of the run is listed as a stop inside a setup:

- **`prove_run_warm`**: `prove_run_fit` with the premise `¬ PoolUninit b.m0.dmem`, and with the narrow end in `layout_of` (`AllocCause`). The two setups' stops are in the empty set, so no state is one;
- **`prove_run_cold`**: the same for each call, where a stop inside a setup comes with the fact that the pool was not set up at the entry. It needs no premise on the pool;
- **`prove_warm`**: `prove_run_warm` in short. The run comes to a return with an error of the input, to the end of the build (2658) with all that the next stage gets, or to a stop, and each listed stop is at the entry of a failed allocation (`AllocAbort`).

**`AllocAbort` speaks of addresses of labels.** That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here. Nor is it said that the run calls neither setup.

No premise speaks of the number of processors, of the system's threads or of the thread ids. The library's trusted contracts, the setups' among them, are premises as in `prove_run` (`ProveLibrary`), but no end here is listed as a stop inside a setup.

**Not covered**: a process with one thread only. It never sets `POOL` up, so the premise is false there.

**Not said**: which request the allocator refused; anything after 2658; and, as for `prove_run_fit`, that no wider stop is earlier on the path.

**The premise `hstart` excludes a refused request for random bytes; coverage of a real process is not established.** `prove_warm_at` (`WarmEach.lean`) allows a refusal.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Layout.X64.Build.S4 (FillsTo)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs Steps Can namedLeg firstLeg SetupsEnd setupsEnd_of)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open scoped List

@[expose] public section

/-- **What a call of Prove with the pool set up comes to**, on the list `L` of all states of its run: a return before `cpu::prove`'s call (`EarlyBack`), a return with status 18 (`LateBack`), the state at 2658
with all that the next stage gets, after `prove_execution`'s entry, 118, 1856 and 2656 in this order (`CommitReadyOn`), or a failed allocation. -/
inductive WarmEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr)
    (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L : List MachineState) : Prop
  | refused {q : MachineState} (mem : q ∈ L) (back : EarlyBack C₀ b tb off M x q)
  | late {f : MachineState} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (mem : f ∈ L) (back : LateBack Block b tb off M t x program y es f)
  | built {f : MachineState} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData}
      (ready : CommitReadyOn Block b (sharedMem tb M t) tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0 [⟨b.m0, Host.addrOf b.k⟩] L f)
  | stopped {st : MachineState} (mem : st ∈ L) (stop : AllocAbort st)

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **Where no setup has a stop, a listed stop is a failed allocation.** -/
theorem RunStop.warm {st : MachineState} (h : RunStop .alloc (fun _ ↦ False) (fun _ ↦ False) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd st) : AllocAbort st := by
  rcases h.allocOnly with h | h | ⟨_, _, _, _, _, h⟩
  · exact h
  · exact (h.ends.elim id id).elim
  · exact h.1.elim

/-- **`prove_run_fit` for a call with the pool set up**: no state of the run is listed as a stop inside a setup. `hstart` excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_run_warm
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut .alloc AtStop (fun _ ↦ False) (fun _ ↦ False) AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_causes (md := .alloc) hasAlloc_alloc hfit (fun _ h ↦ h) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun hu ↦ absurd hu hpool) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`prove_run_fit` with the condition of a setup's stop beside it**: a state inside a setup of `TOPOLOGY` or `POOL` is a stop only if the pool was not set up at Prove's entry. `hstart` excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_run_cold
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut .alloc AtStop (fun st ↦ PoolUninit b.m0.dmem ∧ AtStop st) (fun st ↦ PoolUninit b.m0.dmem ∧ AtStop st) AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_causes (md := .alloc) hasAlloc_alloc hfit (fun _ h ↦ h) (fun _ h ↦ h.2) (fun _ h ↦ h.2) (fun hu ↦ ⟨fun _ _ _ h σ m hm ↦ (h σ m hm).mono fun _ h ↦ h.imp_right (⟨hu, ·⟩),
    fun _ _ h σ T m hm ↦ (h σ T m hm).mono fun _ h ↦ h.imp_right (⟨hu, ·⟩)⟩) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- `RunOut` with no stop in a setup, in short. -/
theorem RunOut.warm [CallShape] {Rp : ReplayFacts x.prog x.input ex} {l : List MachineState}
    (h : RunOut .alloc AtStop (fun _ ↦ False) (fun _ ↦ False) AllocCause C₀ b tb off cd S k ks ke M t x Rp l) (hv : ProverAsm.Statement.ValidInput x) : WarmEnd C₀ b tb off cd M t x Rp l := by
  cases h with
  | refused path _ back => exact .refused (path.subset (List.mem_append_right _ (List.mem_singleton_self _))) back
  | late path _ _ _ _ back => exact .late (path.subset (List.mem_append_right _ (List.mem_singleton_self _))) back
  | built _ _ _ made serial _ _ steps _ _ => exact let ⟨_, h⟩ := readyOn_of_steps steps hv made serial; .built (h.anti (List.singleton_sublist.2 (by simp)))
  | stopped mem stop _ _ _ => exact .stopped mem stop.warm

/-- **A later call, in a process whose pool is set up, has no end that is listed as a stop in a setup.** The premises are those of `prove_run_warm`. `hstart` excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_warm
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ WarmEnd C₀ b tb off cd M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_warm (C₀ := C₀) hpool hfit hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h.warm hv⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunStop.warm
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_warm
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_cold
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_warm
