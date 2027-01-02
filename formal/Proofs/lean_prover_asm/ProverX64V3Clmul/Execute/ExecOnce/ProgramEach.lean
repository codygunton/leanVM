module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverX64V3Clmul.Execute.ExecOnce.CommitReadyOn
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
public import ProverX64V3Clmul.Runtime.MetAt
import ProverAsm.Contract.Prove.Handoff.FaultPublish
import ProverAsm.Contract.Prove.Handoff.LateUnwritten
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverAsm.Heavy

/-!
# One call of `cpu::prove` on a program in memory, on each given execution of it (x86-64)

The premise on the caller is `ProgramCall`: a `Program` is in memory, and `cpu::prove` is called. **`program_call_trace`**: one modeled execution `e` of this call is given (`Trace`). For any valid input and any rate there is a place `n` up to which `ProgramCallEnd` holds of the
states of `e` (`Met`):

- `built`: the statement's executor halts, the stack of the run's layout is not too large, and the states have `prove_execution`'s entry, 118, 1856, 2656 and a state ready for the commitment (2658), in this order (`CommitReadyOn`), with no listed stop among them;
- `late`: the stack is too large, and `cpu::prove` has returned the error;
- `noted`: the run read a cell that was not written, and `cpu::prove` has returned the error;
- `fault`: the executor fails, and `cpu::prove` has returned an error that the statement allows;
- `rate`: the rate is outside `1..=4`, and `cpu::prove` has returned the error;
- `stopped`, `inside`: a listed stop: a failed allocation, or a stop inside a setup, in `layout_of` or inside `segments::run`.

`cpu::prove` makes the setups of `TOPOLOGY` and `POOL` itself, so their contracts stay in the library's.

**Random bytes.** `start` does not run, so its request for random bytes is not in this call. By reading, the setup of `TOPOLOGY` (`perf_cores`) makes one itself, if it runs and the thread's `KEYS` are not drawn. Its contract (`TopologyInitSpec`), a premise, has a named end for a request that does not return (`TopologyInitEnd`).

The named states are states of `e` in their order.

**Not said.** That a call returns a proof: nothing is said after 2658. The six fills on the way to 2658 are not named. Of a later call after an error, nothing. That only one case holds, or that an execution exists. An earlier state at the same address is not excluded: a callee's contract says where the call ends, and not which addresses it runs through. A stop inside a setup, in `layout_of` or inside `segments::run` names its call by a possible run of the machine to that state.

**Open**: the premises of `prove_from_program`, the caller's state (`ProgramCall`) first of all. The layout of the program is a parameter (`CallShape`); where a statement names none, it is the one of the C entry's program (`shimShape`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Execute (ExecError WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (CanIn CanEach Met Runs SetupStopIn SetupsEnd Steps Trace namedLeg)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel StartProgram)
open scoped List

@[expose] public section

/-- **What a call of `cpu::prove` from the context `b` came to**, on the states `L` from its entry, for the program that the caller has in memory. A `ret` is the return to the caller, with the result that the model gives. -/
inductive ProgramCallEnd [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (L : List MachineState) : Prop
  /-- The states have, in this order, the entry, `prove_execution`'s entry, 118, 1856, 2656, and the end of the trace's drop (2658) with all that the next stage gets; and no listed stop is among them. -/
  | built {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (halts : Exec.execute x.prog x.input x.adv = .ok ex)
      (serial : SerialRun x program m1 y es) (fits : ¬ StackTooLarge Block program y es) (ready : ∃ f, CommitReadyOn Block b H tb off cd (fun _ ↦ H) x Rp program y es bl b.σ₀ b.m0 [⟨b.m0, Host.addrOf b.k⟩] L f)
      (clean : ∀ q ∈ L, ¬ RunStop (.limit x.adv) (TopologyInitEnd AtStop) (PoolStops b tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q)
  /-- The stack of the run's layout is too large: the return with that error. -/
  | late {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {f : MachineState} (mem : f ∈ L) (serial : SerialRun x program m1 y es) (large : StackTooLarge Block program y es)
      (ret : CpuLateReturn (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) b.rt b.S b.σ₀ H x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ b.m0 f)
  /-- The run read a cell that was not written: the return with that error. -/
  | noted {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {f : MachineState} (mem : f ∈ L) (serial : SerialRun x program m1 y es) (noted : y.1.unwrittenReads ≠ #[]) (reads : x.ReadsUnwritten)
      (ret : CpuLateReturn (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) b.rt b.S b.σ₀ H x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ b.m0 f)
  /-- The executor fails: the return with an error that the statement allows. -/
  | fault {err : ExecError} {f : MachineState} (mem : f ∈ L) (fails : RunFails x program err) (allowed : x.FaultsWith err.fault.code err.pc)
      (ret : CpuFaultReturn Block (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) b.rt b.S b.σ₀ H x program err b.m0 f)
  /-- The rate is outside `1..=4`: the return with that error. -/
  | rate {f : MachineState} (mem : f ∈ L) (rate : ¬ (1 ≤ x.rho ∧ x.rho ≤ 4)) (pc : f.pc = retOf b.m0) (rsp : rspOf f.data = rspOf b.m0 + 8#64)
      (ret : CpuSharedRet (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) (faultCallees (Block := Block) ⟨0, .outOfMemory⟩) b.rt b.S (callMine b.S b.m0) x program x.rho b.σ₀ H b.m0 f.data)
  /-- A listed stop, for an input on which the executor halts. One inside `segments::run` that is no failed allocation has `eventsFit x.adv = false`: some instruction's hints look at more than `2 ^ 30 - 8` cells. -/
  | stopped {f : MachineState} (mem : f ∈ L) (stop : RunStop (.limit x.adv) (TopologyInitEnd AtStop) (PoolStops b tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd f)
  /-- A listed stop, for an input on which it does not. -/
  | inside {f : MachineState} (mem : f ∈ L) (stop : ProverAsm.Statement.AtAllocFailure f ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ f ∨
      SegStopOf (StopFrom b tb off) (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ f ∨ SegStopLanes (StopFrom b tb off) (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ f)

end

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {e : Nat → MachineState}

/-- What each run comes to, each execution has among its states. -/
private theorem met_of_ends {Q : MachineState → Prop} {P : List MachineState → Prop} {s : MachineState} (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = s) (h : Eventually (step1 Host.exe) Q s) (hP : ∀ L f, f ∈ L → Q f → P L) : ∃ n, Met e P n := by
  subst h0
  exact CanEach.met (i := 0) (.next h fun q hq _ _ ↦ .pure fun L hL ↦ hP L q (hL.subset (List.mem_append_right _ (List.mem_singleton_self q))) hq) ht hbase

/-- **`cpu::prove` on each execution, where the statement's executor halts.** -/
theorem program_run_trace [shape : CallShape]
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ n, Met e (ProgramCallEnd Block (progCtx k rt T σ m) tb off cd S H x program bl) n := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  have hlib := contracts_up B.contracts.1 (show rt.budget ≤ T - 1024 by omega)
  have hpc : Kraken.label! cpuProveLabel = Host.addrOf k := hk.label (j := 0) rfl
  have A := I.atProve hM k
  have hs := publish_start I.pre I.shared I.apart hρ L.path
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv hM hex
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 (hser.noted_nil hv hM hex)
  have hN : SetupsEnd (TopologyInitEnd AtStop) (PoolStops (progCtx k rt T σ m) tb off) rt tb off := .wide
  have exact_ := once_limit_exact StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (Block := Block) hpl hps hkm c1 c2 c3 hs I.loaded hM hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨m, Host.addrOf k⟩ (fun _ ↦ (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨m, Host.addrOf k⟩)))
  have once := once_limit StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (Block := Block) hpl hps hkm c1 c2 c3 hs I.loaded hM hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨m, Host.addrOf k⟩ (fun _ ↦ (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨m, Host.addrOf k⟩)))
  have go := publish_to_execution_pages hk hcw hs A.shared I.tables exact_ hlib.1 (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) (by show T - 1024 + 1024 ≤ T; omega)
  have back := publish_late_error_causes hasAlloc_alloc K L E B hk hcw A hs once hlib.1 (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) fun P hP C hC ↦ runsProg_of_serial hv hM hser hex Rp hparts hP (hC _ _ _)
  rw [hpc] at go back
  let Stop := RunStop (.limit x.adv) (TopologyInitEnd AtStop) (PoolStops (progCtx k rt T σ m) tb off) AllocCause (Runs Host.exe ⟨m, Host.addrOf k⟩) (progCtx k rt T σ m) tb off cd
  -- the way to `prove_execution`'s entry and on from it, and the return with an error
  have both : CanIn .each ⟨m, Host.addrOf k⟩ [⟨m, Host.addrOf k⟩] ⟨m, Host.addrOf k⟩ fun L ↦
      ((∃ q ∈ L, Stop q) ∨ EntryOnOf namedLeg (PoolStops (progCtx k rt T σ m) tb off) AllocCause Block PagesOf (progCtx k rt T σ m) tb off cd (fun _ ↦ H) x Rp program y es bl σ m L [⟨m, Host.addrOf k⟩, ⟨m, Host.addrOf k⟩]) ∧
      ((∃ q ∈ L, Stop q) ∨ ¬ StackTooLarge Block program y es ∨ ∃ f ∈ L, CpuLateReturn (publishVocab tb off σ m m.dmem) rt T σ H x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m f) := by
    refine .and (.next go fun q hq _ hr ↦ ?_) (.next back fun q hq _ hr ↦ .pure fun _ hL ↦ ?_)
    · rcases hq with ⟨C, P, hP, hC, e1, e2⟩ | hq
      · obtain ⟨mx, pc⟩ := q
        obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
        obtain ⟨σ1, _, _, ebl, kbl, cold, Th, pool, wp, sc, hran, hrun⟩ := execution_inCuts_causes_in hasAlloc_alloc (fun _ ↦ hN.hole B.df (Nat.le_add_right _ 8) (pool_at_build (b := progCtx k rt T σ m) B)) (b0 := ⟨m, Host.addrOf k⟩)
          K L E B hv (runsProg_of_serial hv hM hser hex Rp hparts hP.1 (hC _ _ _)) A e1 e2
        obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
        obtain rfl := Except.ok.inj he
        exact hrun.mono fun _ hL h ↦ .inr ⟨_, hL, mx, P, C, rfl, hP, hC, e1, e2, σ1, ebl, kbl, cold, Th, pool, wp, sc, h⟩
      · refine .pure fun _ hL ↦ .inl ⟨q, hL.subset (List.mem_append_right _ (List.mem_singleton_self q)), ?_⟩
        rcases hq.resolve_right fun hn ↦ hn hr with h | h | h
        · exact .alloc (.inl h)
        · exact .setup h
        · exact .segment (.inr ⟨h.1, h.2.1⟩)
    · have hq' : q ∈ _ := hL.subset (List.mem_append_right _ (List.mem_singleton_self q))
      rcases hq with h | h | ⟨_, h1, h⟩ | h
      · exact .inr (.inl fun hs ↦ h.2 ((lateResult_iff hu).2 hs))
      · exact .inr (.inr ⟨q, hq', h⟩)
      · exact .inl ⟨q, hq', .layout (hpc ▸ h1) h⟩
      · refine .inl ⟨q, hq', ?_⟩
        rcases h.resolve_right fun hn ↦ hn hr with h | h | h
        · exact .alloc (.inl h)
        · exact .setup h
        · exact .segment (.inr ⟨h.1, h.2.1⟩)
  rw [← h0] at both
  obtain ⟨n, h⟩ := CanEach.met (i := 0) both ht hbase
  refine ⟨n, h.mono fun l hl ⟨j1, j2⟩ ↦ ?_⟩
  rw [h0] at hl j1 j2 ⊢
  by_cases hn : ∃ q ∈ (⟨m, Host.addrOf k⟩ :: l : List MachineState), Stop q
  · obtain ⟨q, hq, h⟩ := hn
    exact .stopped hq h
  replace hn : ∀ q ∈ (⟨m, Host.addrOf k⟩ :: l : List MachineState), ¬ Stop q := fun q hq h ↦ hn ⟨q, hq, h⟩
  have noStop {p : Prop} (h : (∃ q ∈ (⟨m, Host.addrOf k⟩ :: l : List MachineState), Stop q) ∨ p) : p := h.resolve_left fun ⟨q, hq, h⟩ ↦ hn q hq h
  by_cases hbig : StackTooLarge Block program y es
  · obtain ⟨f, hf, h⟩ := (noStop j2).resolve_left fun h ↦ h hbig
    exact .late hf hser hbig h
  have h := (noStop j1).whole_on (H := H) (fun _ hq ↦ (hl.onPath.mem hq).1) hn A I.loaded (fun _ hc ↦ ⟨hc, id, fun _ _ _ _ ↦ rfl⟩) (Er := False) fun h ↦ hbig ((lateResult_iff hu).1 (h (by show 3968 ≤ T; omega)))
  exact .built hex hser hbig ((h.readyOn hv hM hser).imp fun _ h ↦ h.anti (List.sublist_append_left _ [_])) hn

/-- **`cpu::prove` on each execution, where the statement's executor fails.** -/
theorem program_fault_trace [shape : CallShape] {pc : Nat} {f : Exec.Fault}
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    ∃ n, Met e (ProgramCallEnd Block (progCtx k rt T σ m) tb off cd S H x program bl) n := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show rt.budget ≤ T - 1024 by omega)
  have hpc : Kraken.label! cpuProveLabel = Host.addrOf k := hk.label (j := 0) rfl
  have A := I.atProve hM k
  have hs := publish_start I.pre I.shared I.apart hρ L.path
  have key := envLookup_once hvar hget hge hs B.contracts h1 h3
  have fails (err : ExecError) (hf : RunFails x program err) (hal : x.FaultsWith err.fault.code err.pc) : ∃ n, Met e (ProgramCallEnd Block (progCtx k rt T σ m) tb off cd S H x program bl) n := by
    have go := publish_fault hk hcw A hs (once_tied_fault_closed_on (Block := Block) hpl hps hkm c1 c2 c3 hs I.loaded hM hv hf B.contracts B.df key h1 h2 h3 ⟨m, Host.addrOf k⟩) hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) (by show 1024 ≤ T; omega)
    rw [hpc] at go
    exact met_of_ends ht hbase h0 (untie (.refl _) (go.mono fun _ h ↦ h.symm)) fun _ _ hf' h ↦ h.1.elim (fun h ↦ .inside hf' (h.imp_right (Or.imp_right .inr))) (.fault (b := progCtx k rt T σ m) hf' hf hal)
  rcases faultRun_of_fails hv hM hx with ⟨m1, y, es, hser, hne, hR⟩ | hb | ⟨m1, err, hf, hal, -⟩
  · have hu : (serialExec (Block := Block) program y es).unconstrainedReads ≠ [] := fun h ↦ hne (Array.toList_eq_nil_iff.1 h)
    have go := publish_unwritten K.head B hk hcw A hs (once_tied_on (Block := Block) hpl hps hkm c1 c2 c3 hs I.loaded hM hv hser B.contracts B.df key h1 h2 h3 ⟨m, Host.addrOf k⟩) hlib.1 (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) hu
    rw [hpc] at go
    exact met_of_ends ht hbase h0 (untie (.refl _) (go.mono fun _ h ↦ h.symm)) fun _ _ hf' h ↦ h.1.elim (fun h ↦ .inside hf' (h.imp And.left (Or.imp_right .inl))) (.noted (b := progCtx k rt T σ m) hf' hser hne hR)
  · have hF := execution_of_frame hv (hb.trans_eq (mainFrame_onePlan hv hM))
    exact fails ⟨0, .outOfMemory⟩ (.inr ⟨hb, rfl⟩) ⟨by decide, by decide, .inl ⟨0, .outOfMemory, hF, rfl, rfl⟩⟩
  · exact fails err (.inl ⟨m1, hf⟩) hal

/-- **One call of `cpu::prove`, for any valid input and any rate, on each execution of it**: a place up to which `ProgramCallEnd` holds of the execution's own states. `T`: the stack below the call. `hRp`: the facts on the replay of a run that halts. -/
theorem program_call_trace [shape : CallShape]
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x)
    -- `e` is one execution from `cpu::prove`'s entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨m, Host.addrOf k⟩)
    (hRp : ∀ {ex}, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ n, Met e (ProgramCallEnd Block (progCtx k rt T σ m) tb off cd S H x program bl) n := by
  by_cases hρ : 1 ≤ x.rho ∧ x.rho ≤ 4
  · cases hx : x.execution with
    | ok ex =>
      obtain ⟨Rp, hparts⟩ := hRp hx
      exact program_run_trace hl hm hk hcd L E B hge h1 h2 h3 I hM hv hρ ht hbase h0 hx Rp hparts
    | error r => exact program_fault_trace hl hm hk hcd L B hge h1 h2 h3 I hM hv hρ ht hbase h0 hx
  · have b1 := B.build
    have go := publish_rate (C := faultCallees (Block := Block) ⟨0, .outOfMemory⟩) (Stp := fun _ ↦ False) hk (I.atProve hM k) hρ (by show 1024 ≤ T; omega)
    rw [show Kraken.label! cpuProveLabel = Host.addrOf k from hk.label (j := 0) rfl] at go
    exact met_of_ends ht hbase h0 go fun _ _ hf h ↦ let ⟨a, b, c⟩ := h.resolve_right id; .rate (b := progCtx k rt T σ m) hf hρ a b c

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_call_trace
