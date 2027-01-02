module

public import ProverAsm.Contract.Prove.Handoff.LatePublish
public import ProverAsm.Contract.Prove.SetupsSet
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramEach
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Runtime.SetupNarrow
import ProverAsm.Heavy

/-!
# One call of `cpu::prove` that starts with `TOPOLOGY` set, on each given execution of it (x86-64)

`TOPOLOGY` holds the number of threads. The first call that asks for it detects the processors, and this setup can stop in ways that no later part of the run can. Here the memory at `cpu::prove`'s entry has it set already.

- **`program_run_set_trace`**: `program_run_trace` for such an entry: no state is listed as a stop of the kind `setup` inside `TOPOLOGY`'s setup;
- **`program_run_ready_trace`**: and `POOL` is set up too: no state is listed as a stop of the kind `setup`;
- `program_run_from_trace`: both from one text, with the setups' ends as parameters.

**The facts on the entry are premises on the state there; no caller is shown to meet them.** The aggregation's code runs the release's own setups before this call, and nothing here is proved of that code. The pinned C entry starts in another state. A result
on one of the two says nothing of the other.

**Not said.** That the run calls neither setup: only that no listed stop is of the kind `setup` there; a failed allocation is of the kind `alloc` wherever it is. The case `built` excludes the listed stops, so here it says nothing of an earlier state that is a
stop inside `TOPOLOGY`'s setup, and `program_run_trace` does: these theorems do not replace it. An input on which the executor fails is not covered (`program_fault_trace` and `program_call_trace` keep both setups), so a caller that does not know if the
executor halts gets nothing new. The setups' trusted contracts stay premises, in `ProveLibraryDf`. What
`ProgramEach` does not say, this does not say either. A process with one thread may never set `POOL` up; the second theorem does not speak of it.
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

/-- **What a call of `cpu::prove` from the context `b` came to**, on the states `L` from its entry, where the executor halts: `ProgramCallEnd`'s cases for such an input, with the setups' ends in `Et` and `Ep`. For `tp = true` a return with an error
leaves `TOPOLOGY` set. -/
inductive ProgramRunEnd [CallShape] [Host] (tp : Bool) (Et Ep : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (L : List MachineState) : Prop
  /-- The states have, in this order, the entry, `prove_execution`'s entry, 118, 1856, 2656, and the end of the trace's drop (2658) with all that the next stage gets; and no listed stop is among them. -/
  | built {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (halts : Exec.execute x.prog x.input x.adv = .ok ex)
      (serial : SerialRun x program m1 y es) (fits : ¬ StackTooLarge Block program y es) (ready : ∃ f, CommitReadyOn Block b H tb off cd (fun _ ↦ H) x Rp program y es bl b.σ₀ b.m0 [⟨b.m0, Host.addrOf b.k⟩] L f)
      (clean : ∀ q ∈ L, ¬ RunStop (.limit x.adv) Et Ep AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q)
  /-- The stack of the run's layout is too large: the return with that error. -/
  | late {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {f : MachineState} (mem : f ∈ L) (serial : SerialRun x program m1 y es) (large : StackTooLarge Block program y es)
      (ret : CpuLateReturn ((publishVocab tb off b.σ₀ b.m0 b.m0.dmem).topoIf tp) b.rt b.S b.σ₀ H x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ b.m0 f)
  /-- A listed stop. One inside `segments::run` that is no failed allocation has `eventsFit x.adv = false`: some instruction's hints look at more than `2 ^ 30 - 8` cells. -/
  | stopped {f : MachineState} (mem : f ∈ L) (stop : RunStop (.limit x.adv) Et Ep AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd f)

end

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {e : Nat → MachineState}

/-- **`program_run_trace` for an entry that may have `TOPOLOGY` set** (`hT`), with the setups' ends in `Et` and `Ep` as far as this run can call them (`hN`). -/
theorem program_run_from_trace [shape : CallShape] {tp : Bool} {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st)
    -- The setups' ends, and `TOPOLOGY` at the entry. For `tp = true` a premise on the state there; no caller is shown to meet it.
    (hN : ProverX64V3Clmul.DispKit.SetupsFrom tp m.dmem Et Ep rt tb off) (hT : tp = true → TopologySet m.dmem)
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
    ∃ n, Met e (ProgramRunEnd tp Et Ep Block (progCtx k rt T σ m) tb off cd S H x program bl) n := by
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
  have exact_ := once_limit_exact_from (tp := tp) hW hEt hEp (Block := Block) hpl hps hkm c1 c2 c3 hs I.loaded hM hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨m, Host.addrOf k⟩ hN
  have once := once_limit_from (tp := tp) hW hEt hEp (Block := Block) hpl hps hkm c1 c2 c3 hs I.loaded hM hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨m, Host.addrOf k⟩ hN
  have go := publish_to_execution_from (N := PagesOf) hk hcw hs A.shared I.tables hT exact_ hlib.1 (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) (by show T - 1024 + 1024 ≤ T; omega)
  have back := publish_late_error_from hasAlloc_alloc K L E B hk hcw A hs hT once hlib.1 (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) fun P hP C hC ↦ runsProg_of_serial hv hM hser hex Rp hparts hP (hC _ _ _)
  rw [hpc] at go back
  let Stop := RunStop (.limit x.adv) Et Ep AllocCause (Runs Host.exe ⟨m, Host.addrOf k⟩) (progCtx k rt T σ m) tb off cd
  -- the way to `prove_execution`'s entry and on from it, and the return with an error
  have both : CanIn .each ⟨m, Host.addrOf k⟩ [⟨m, Host.addrOf k⟩] ⟨m, Host.addrOf k⟩ fun L ↦
      ((∃ q ∈ L, Stop q) ∨ EntryOnOf namedLeg Ep AllocCause Block PagesOf (progCtx k rt T σ m) tb off cd (fun _ ↦ H) x Rp program y es bl σ m L [⟨m, Host.addrOf k⟩, ⟨m, Host.addrOf k⟩]) ∧
      ((∃ q ∈ L, Stop q) ∨ ¬ StackTooLarge Block program y es ∨ ∃ f ∈ L, CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) rt T σ H x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m f) := by
    refine .and (.next go fun q hq _ hr ↦ ?_) (.next back fun q hq _ hr ↦ .pure fun _ hL ↦ ?_)
    · rcases hq with ⟨C, P, hP, hC, e1, e2⟩ | hq
      · obtain ⟨mx, pc⟩ := q
        obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
        obtain ⟨σ1, _, _, ebl, kbl, cold, Th, pool, wp, sc, hran, hrun⟩ := execution_inCuts_causes_in hasAlloc_alloc (fun hu ↦ ((hN.pool hu).run (Nat.le_add_right _ 8) (pool_at_build (b := progCtx k rt T σ m) B) (B.df.up (Nat.le_add_right _ 8)).pool).hole) (b0 := ⟨m, Host.addrOf k⟩)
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

/-- **`cpu::prove` from an entry with `TOPOLOGY` set, on each execution, where the executor halts**: no state is listed as a stop of the kind `setup` inside `TOPOLOGY`'s setup. This does not replace `program_run_trace`. `hT` is a premise on the state at entry; no caller is shown to meet it. -/
theorem program_run_set_trace [shape : CallShape]
    -- `TOPOLOGY` is set at the entry.
    (hT : TopologySet m.dmem)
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
    ∃ n, Met e (ProgramRunEnd true (fun _ ↦ False) (PoolStops (progCtx k rt T σ m) tb off) Block (progCtx k rt T σ m) tb off cd S H x program bl) n :=
  program_run_from_trace (W := StopFrom (progCtx k rt T σ m) tb off) StopOrPool.of_stop (fun _ h ↦ h.elim) StopOrPool.of_pool ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ (ProverX64V3Clmul.DispKit.SetupsEnd.wide).poolEnds⟩ (fun _ ↦ hT) hl hm hk hcd L E B hge h1 h2 h3 I hM hv hρ ht hbase h0 hex Rp hparts

/-- **`cpu::prove` from an entry with `TOPOLOGY` and `POOL` set up, on each execution, where the executor halts**: no state is listed as a stop of the kind `setup`. This does not replace `program_run_trace`. `hset` is a premise on the state at entry; no caller is shown to meet it. -/
theorem program_run_ready_trace [shape : CallShape]
    -- `TOPOLOGY` and `POOL` are set up at the entry.
    (hset : SetupsSet m.dmem)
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
    ∃ n, Met e (ProgramRunEnd true (fun _ ↦ False) (fun _ ↦ False) Block (progCtx k rt T σ m) tb off cd S H x program bl) n :=
  program_run_from_trace (W := AtStop) (fun _ h ↦ h) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) ⟨fun h ↦ Bool.noConfusion h, fun hu ↦ absurd hu hset.pool⟩ (fun _ ↦ hset.topo) hl hm hk hcd L E B hge h1 h2 h3 I hM hv hρ ht hbase h0 hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_run_from_trace
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_run_set_trace
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_run_ready_trace
