module

public import ProverX64V3Clmul.Execute.ExecOnce.CallEnds
public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtStart
public import ProverAsm.Contract.Prove.SetupsSet
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Runtime.SetupsFrom
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Heavy

/-!
# One given execution of a Rust caller's call of `cpu::prove`, for any valid input (x86-64)

A Rust caller has a `Program` in memory and calls `cpu::prove` (`ProgramCall`); `r` is one execution from its entry. There is no `start`, so no status 4 or 16 and no request of `start` for random bytes. `TOPOLOGY`'s setup can make such a request, where the thread has drawn no random keys; its trusted contract (`TopologyInitSpec`) has a return, a stop entry, or one of the named ends for a run that need not return, such as a request without an answer (`TopologyInitEnd`). With `TOPOLOGY` set at the call the code makes no such request (by reading); `program_ends_set` says, for a run that halts, that no listed stop is inside that setup. An error ends at `cpu::prove`'s return.

- **`program_ends`**: `CallEndsTo69` for any ends of the two setups with `SetupsEnd`, asked only where the pool is not set up at the call;
- **`program_ends_set`**: the same for a call that comes with `TOPOLOGY` set: for a run that halts, no listed stop is inside `TOPOLOGY`'s setup. `hT` is a premise on the state at the entry; no caller is shown to meet it. A run that fails keeps the ends of both setups (`hN`).

**One thread.** The states of `r` are those of the calling thread, in the view of its memory that the trusted contracts give (LibraryView, `TCB-runtime.md`). What the pool's workers do is in it only where a call of the pool's setup or of `drain` ends (`PoolInitSpec`; `DrainSpec`, with `Late`). Nothing is said of a worker's program counter, or of what a worker writes between two such calls.

**Not said**: that some caller comes with `TOPOLOGY` set, or is a `ProgramCall`. `TOPOLOGY`'s trusted contract stays in `RuntimeContracts`, though no end of a run that halts speaks of it. What `CallEnds.lean` does not say.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput faultStatus)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Orch (Callees Execution)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OrOff PoolEnds Runs SetupStopOf SetupsEnd Trace)
open ProverX64V3Clmul.Shim (cpuProveLabel)

public section

variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke T : Nat} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {Et Ep Ef : MachineState → Prop} {rt : Runtime} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}

/-- **What one given execution of a Rust caller's call of `cpu::prove` comes to.** `T`: the stack below the call.  For the program in the layout `shape`. -/
theorem program_ends_on [shape : ProverAsm.Model.End.Repr.CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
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
    CallEndsTo69 r Block PagesOf Et Ep Et (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolStartAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  have hst : PublishStart rt tb off T x program bl x.rho σ H m := publish_start I.pre I.shared I.apart hρ L.path
  call_endsTo69 (b := progCtx kp rt T σ m) (Hm := fun _ ↦ H) (N := PagesOf) (fun h ↦ h.1) hl hm hke hkp L E B hv hρ hr hbase (fun n _ ↦ (show r 0 = ⟨(progCtx kp rt T σ m).m0, Host.addrOf (progCtx kp rt T σ m).k⟩ from h0) ▸ hr.runs (Nat.zero_le n)) (I.atProve hM kp) I.apart I.tables
    (h0.trans (by rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl]))
    (fun hser ↦ once_run (b := progCtx kp rt T σ m) (Sc := Sc) hf hl hm B hge h1 h2 h3 hv hM hst I.loaded hN hser) (fun hrun ↦ once_fault (b := progCtx kp rt T σ m) (Sc := Sc) hf hl hm B hge h1 h2 h3 hv hM hst I.loaded hN hrun)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    hrep fun hz h hR hM ↦ poolStart_of_known (b := progCtx kp rt T σ m) (runCode hl hm hke) B hr hbase hz h hR hM

/-- **What one given execution of a Rust caller's call of `cpu::prove` comes to.** `T`: the stack below the call.  The C entry's layout (`shimShape`): `program_ends_on`. -/
theorem program_ends
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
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
    CallEndsTo69 r Block PagesOf Et Ep Et (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolStartAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  program_ends_on hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 hN


/-- **`execute_once` in a call of `cpu::prove` that comes with `TOPOLOGY` set**, for a run that halts: no listed stop is inside `TOPOLOGY`'s setup, and `TOPOLOGY` is set at the return. -/
private theorem once_set [ProverAsm.Model.End.Repr.CallShape] {b : ProverX64V3Clmul.Shim.Ctx} {H0 : BitVec 64 → Prop} (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hl : ListPlaced) (hm : MorePlaced) (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off)
    (hge : GetenvDbgProfSpec b.rt b.rt.budget) (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program)
    (hst : PublishStart b.rt tb off b.S x program bl x.rho σ H0 m) (hld : ExecLoaded (fun q ↦ callMine b.S m q ∨ HeldMem σ H0 q) σ m tb off) (hN : PoolUninit m.dmem → PoolEnds Ep b.rt tb off)
    {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es) :
    ExecuteOnceSharedIn (fun st ↦ ListedStop (fun _ ↦ False) Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ((publishVocab tb off σ m m.dmem).topoIf true) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
      (oneRun (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block PagesOf) b.rt (S + segRunFrame + frameSize) x (fun q ↦ callMine b.S m q ∨ HeldMem σ H0 q) σ m := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  exact fun σ' H program' bl' seg m' hm' ↦ (once_limit_exact_from (tp := true) (Block := Block) (W := fun st ↦ AtStop st ∨ Ep st) (Et := fun _ ↦ False) (Ep := Ep) (fun _ ↦ .inl) (fun _ h ↦ h.elim) (fun _ ↦ .inr) hpl hps hkm c1 c2 c3 hst hld made hv hser B.contracts B.df
    (envLookup_once hvar hget hge hst B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ ⟨fun h ↦ Bool.noConfusion h, hN⟩ σ' H program' bl' seg m' hm').mono fun _ h ↦ h.imp_right (·.imp_left fun h ↦ by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr h
      · exact Bool.noConfusion (h.1.symm.trans hf))

/-- **The same for a call that comes with `TOPOLOGY` set**: for a run that halts, the listed stops are a failed allocation and an end inside `POOL`'s setup. `hT` is a premise on the state at the entry; no caller is shown to meet it. A return with 17 or 18 leaves `TOPOLOGY` set.  For the program in the layout `shape`. -/
theorem program_ends_set_on [shape : ProverAsm.Model.End.Repr.CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- `TOPOLOGY` is set at the entry. No caller is shown to meet this.
    (hT : TopologySet m.dmem)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups for a run that fails: `Ef` for `TOPOLOGY`'s, `Ep` for `POOL`'s. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Ef r) (OrOff Ep r) rt tb off) :
    CallEndsTo69 r Block PagesOf (fun _ ↦ False) Ep Ef (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolStartAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 true :=
  have hst : PublishStart rt tb off T x program bl x.rho σ H m := publish_start I.pre I.shared I.apart hρ L.path
  call_endsTo69_from (tp := true) (b := progCtx kp rt T σ m) (Hm := fun _ ↦ H) (N := PagesOf) (fun h ↦ h.1) hl hm hke hkp L E B hv hρ hr hbase (fun n _ ↦ (show r 0 = ⟨(progCtx kp rt T σ m).m0, Host.addrOf (progCtx kp rt T σ m).k⟩ from h0) ▸ hr.runs (Nat.zero_le n)) (I.atProve hM kp) I.apart I.tables (fun _ ↦ hT)
    (h0.trans (by rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl]))
    (fun hser σ' H' program' bl' seg m' hm' ↦ (once_set (b := progCtx kp rt T σ m) (Sc := Sc) hf hl hm B hge h1 h2 h3 hv hM hst I.loaded (fun hu ↦ (hN hu).poolEnds) hser σ' H' program' bl' seg m' hm').mono fun _ h ↦ h.imp_right (·.imp_left (·.imp_right (·.imp_left fun ⟨_, _, _, _, h⟩ ↦ h.1.elim))))
    (fun hrun ↦ once_fault (b := progCtx kp rt T σ m) (Sc := Sc) hf hl hm B hge h1 h2 h3 hv hM hst I.loaded hN hrun) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    hrep fun hz h hR hM ↦ poolStart_of_known (b := progCtx kp rt T σ m) (runCode hl hm hke) B hr hbase hz h hR hM

/-- **The same for a call that comes with `TOPOLOGY` set**: for a run that halts, the listed stops are a failed allocation and an end inside `POOL`'s setup. `hT` is a premise on the state at the entry; no caller is shown to meet it. A return with 17 or 18 leaves `TOPOLOGY` set.  The C entry's layout (`shimShape`): `program_ends_set_on`. -/
theorem program_ends_set
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- `TOPOLOGY` is set at the entry. No caller is shown to meet this.
    (hT : TopologySet m.dmem)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups for a run that fails: `Ef` for `TOPOLOGY`'s, `Ep` for `POOL`'s. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Ef r) (OrOff Ep r) rt tb off) :
    CallEndsTo69 r Block PagesOf (fun _ ↦ False) Ep Ef (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolStartAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 true :=
  program_ends_set_on hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hT hrep hr hbase h0 hN


end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_ends_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_ends_set_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_ends_set
