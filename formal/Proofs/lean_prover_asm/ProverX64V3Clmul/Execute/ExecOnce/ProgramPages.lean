module

public import ProverX64V3Clmul.Execute.ExecOnce.ProgramWordsAt
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.OnceNarrow
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Runtime.SetupsFrom
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Heavy

/-!
# P.08 on one given execution, with the exact page count (x86-64)

- `EachPages N`: the counts `N` hold of each run of `execute_once` on the input. `program_ends_pages`: then `program_ends` holds with `N` in place of `PagesOf`;
- `pagesExact_each`: the exact count holds of each run, if the serial run covers a cell after each state at a marked `pc` (`GrowsAfterMarks`);
- **`program_words_exact`**: under that condition P.08's words at 23, 69 and 118 have the serial run's page count.

The condition is on `execute_once`'s serial run of the given program and input, with an unwritten read or not. For a run with an unwritten read (status 17) the words are those at 23 only.

**Weaker than `P08ExecutionPublication`**: that text has the serial run's page count for each program that halts, with no such condition. **Not said**: that a program meets the condition. For the pinned guest see `guest_grows`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (eventsFit run0 GrowsAfterMarks)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OrOff Runs SetupStopOf SetupsEnd SetupsFrom Trace)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Wave0 (Completed)

public section

variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke T : Nat} {Block : Type} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Et Ep Ef : MachineState → Prop} {rt : Runtime} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}

/-- **`once_limit_exact` for the page counts `N`** and hints that look at few cells (`hf`): the stops are a failed allocation and an end inside a setup. -/
theorem once_fits_pages [ProverAsm.Model.End.Repr.CallShape] {S0 Sl k ks km : Nat} {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es) (hpg : EachPages N x program y es) (hf : eventsFit x.adv = true)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState)
    (hN : PoolUninit m0.dmem → SetupsEnd Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st) ∨ ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
      (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  let G (st : MachineState) : Prop := AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st
  have h0 : SetupsFrom false m0.dmem Et Ep (rt.withBudget Sl) tb off := .of_setups hN
  have hset := h0.tied (s0 := s0) (G := G) fun _ _ h ↦ .inr h
  exact once_closed_seg_tight_pages (tp := false) hpl hkm hcode h hs loaded hsp hv hser hpg hRC hdk henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok hset
    (segRun_closed_narrow_pool hps h hx loaded hsp hv hRC hdk h1 h2 h3 hser hf (fun _ h ↦ .inl (.inl h)) hset.pool)

/-- **`once_run` for the page counts `N`.** -/
theorem once_run_pages [ProverAsm.Model.End.Repr.CallShape] {b : ProverX64V3Clmul.Shim.Ctx} {H0 : BitVec 64 → Prop} (hf : eventsFit x.adv = true) (hl : ListPlaced) (hm : MorePlaced) (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off)
    (hge : GetenvDbgProfSpec b.rt b.rt.budget) (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program)
    (hst : PublishStart b.rt tb off b.S x program bl x.rho σ H0 m) (hld : ExecLoaded (fun q ↦ callMine b.S m q ∨ HeldMem σ H0 q) σ m tb off) (hN : PoolUninit m.dmem → SetupsEnd Et Ep b.rt tb off)
    {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es) (hpg : EachPages N x program y es) :
    ExecuteOnceSharedIn (fun st ↦ ListedStop Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩)
      (pagedReprOf Block N) b.rt (S + segRunFrame + frameSize) x (fun q ↦ callMine b.S m q ∨ HeldMem σ H0 q) σ m := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  exact fun σ' H program' bl' seg m' hm' ↦ (once_fits_pages (Block := Block) (N := N) (Et := Et) (Ep := Ep) hpl hps hkm c1 c2 c3 hst hld made hv hser hpg hf B.contracts B.df (envLookup_once hvar hget hge hst B.contracts h1 h3) h1 h2 h3
    ⟨b.m0, Host.addrOf b.k⟩ hN σ' H program' bl' seg m' hm').mono fun _ h ↦ h

/-- **`program_ends` for the page counts `N`** that hold of each run on the input (`hpg`).  For the program in the layout `shape`. -/
theorem program_ends_pages_on [shape : ProverAsm.Model.End.Repr.CallShape] (hNp : ∀ {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {P : Nat}, N e P → e.mem.pages ≤ P)
    (hpg : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es → EachPages N x program y es)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off) :
    CallEndsTo69 r Block N Et Ep Et (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolStartAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  have hst : PublishStart rt tb off T x program bl x.rho σ H m := publish_start I.pre I.shared I.apart hρ L.path
  call_endsTo69 (b := progCtx kp rt T σ m) (Hm := fun _ ↦ H) (N := N) hNp hl hm hke hkp L E B hv hρ hr hbase (fun n _ ↦ (show r 0 = ⟨(progCtx kp rt T σ m).m0, Host.addrOf (progCtx kp rt T σ m).k⟩ from h0) ▸ hr.runs (Nat.zero_le n)) (I.atProve hM kp) I.apart I.tables
    (h0.trans (by rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl]))
    (fun hser ↦ once_run_pages (b := progCtx kp rt T σ m) (Sc := Sc) hf hl hm B hge h1 h2 h3 hv hM hst I.loaded hN hser (hpg hser)) (fun hrun ↦ once_fault (b := progCtx kp rt T σ m) (Sc := Sc) hf hl hm B hge h1 h2 h3 hv hM hst I.loaded hN hrun)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    hrep fun hz h hR hM ↦ poolStart_of_known (b := progCtx kp rt T σ m) (runCode hl hm hke) B hr hbase hz h hR hM

/-- **`program_ends` for the page counts `N`** that hold of each run on the input (`hpg`).  The C entry's layout (`shimShape`): `program_ends_pages_on`. -/
theorem program_ends_pages (hNp : ∀ {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {P : Nat}, N e P → e.mem.pages ≤ P)
    (hpg : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es → EachPages N x program y es)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off) :
    CallEndsTo69 r Block N Et Ep Et (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolStartAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  program_ends_pages_on hNp hpg hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 hN


omit [Host] in
/-- **Each run on the input has the serial run's pages**, if the serial run covers a cell after each state at a marked `pc`. -/
theorem pagesExact_each (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es)
    (hg : GrowsAfterMarks (onePlan program) (m1, run0 (onePlan program), #[]) y) : EachPages (Block := Block) PagesExact x program y es := by
  intro _ _ _ _ hrun
  exact run_pages_exact hv hsp hser hg hrun

/-- **P.08 for one given execution of a Rust caller's call of `cpu::prove`, with the serial run's page count**, for a program that halts (`hcomp`) and whose serial run covers a cell after each state at a marked `pc` (`hg`). `T`: the stack below the
call; `Sl`: `layout_of`'s. The other premises are `program_words_at`'s.  For the program in the layout `shape`. -/
theorem program_words_exact_on [shape : ProverAsm.Model.End.Repr.CallShape] {Sl : Nat} (hSl : Sl + 3968 ≤ T) {y : WalkState GPow} {es : List Emit}
    -- The serial run covers a cell after each state at a marked `pc`.
    (hg : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow}, SerialRun x program m1 y es → GrowsAfterMarks (onePlan program) (m1, run0 (onePlan program), #[]) y)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt (Sl + 3968) Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The serial run halts in `y`, with the instructions `es`.
    (hcomp : Completed x program y es)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- They are stop entries, the setup's own entry, or the places of its named ends: `topoOwn_kind`, `poolOwn_kind`.
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : PoolKind Ep) :
    PublishedCall PagesExact r Et Ep (LayoutStop r rt Sl ke) kp ke (progCtx kp rt (Sl + 3968) σ m) tb off x σ program bl m 0 H false y es := by
  have I' := I.down hSl
  have hNp : ∀ {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)} {P : Nat}, PagesExact e P → e.mem.pages ≤ P := fun h ↦ Nat.le_of_eq (Eq.symm h)
  have hends := program_ends_pages_on (Block := Unit) (N := PagesExact) hNp (fun {m1 y' es'} hser ↦ by
    obtain ⟨m2, h2⟩ := hcomp.serial
    obtain ⟨rfl, rfl⟩ := serial_unique h2 hser
    exact pagesExact_each hv hM hser (hg hser)) hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I' hM hrep hr hbase h0 hN
  have h := publishedCall_of_ends (b := progCtx kp rt (Sl + 3968) σ m) hNp hl hkp hke ht hp hv hM I'.pre hcomp hends
  rwa [Nat.add_sub_cancel] at h

/-- **P.08 for one given execution of a Rust caller's call of `cpu::prove`, with the serial run's page count**, for a program that halts (`hcomp`) and whose serial run covers a cell after each state at a marked `pc` (`hg`). `T`: the stack below the
call; `Sl`: `layout_of`'s. The other premises are `program_words_at`'s.  The C entry's layout (`shimShape`): `program_words_exact_on`. -/
theorem program_words_exact {Sl : Nat} (hSl : Sl + 3968 ≤ T) {y : WalkState GPow} {es : List Emit}
    -- The serial run covers a cell after each state at a marked `pc`.
    (hg : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow}, SerialRun x program m1 y es → GrowsAfterMarks (onePlan program) (m1, run0 (onePlan program), #[]) y)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt (Sl + 3968) Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The serial run halts in `y`, with the instructions `es`.
    (hcomp : Completed x program y es)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- They are stop entries, the setup's own entry, or the places of its named ends: `topoOwn_kind`, `poolOwn_kind`.
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : PoolKind Ep) :
    PublishedCall PagesExact r Et Ep (LayoutStop r rt Sl ke) kp ke (progCtx kp rt (Sl + 3968) σ m) tb off x σ program bl m 0 H false y es :=
  program_words_exact_on hSl hg hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hcomp hr hbase h0 hN ht hp


end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_ends_pages_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_ends_pages
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_words_exact_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_words_exact
