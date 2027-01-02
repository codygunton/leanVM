module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.SegCutsAtRun
public import ProverX64V3Clmul.Execute.SegRun.Top.SegJoin
import ProverX64V3Clmul.Execute.ExecOnce.SeedStops
import ProverAsm.Heavy

/-!
# The completed events of `segments::run` in the run from Prove's entry (x86-64)

**`prove_to_segjoin`**: as `prove_to_segcuts`, and from the launch of the first dispatch on: the workers' join, or a stop. At the join `EventsJoined` holds. Its clause on the output
slots is conditional: IF the model's segments all run (`RunSegs` gives a result), slot `i` holds the model's segment `i` with its events. Three arms, by the pool's state at two points of the
run:

- `kept`: it was set up at the call of `execute_once`, or there is one thread, and no worker;
- `planned`: two threads or more; it was not set up at the call of `execute_once`, and it is at the launch. The statement does not say which code set it up between the two;
- `cold`: it is not set up at the launch; the run goes through the setup, and the call goes on from the setup's end (`coldCtx`).

The stops: `ClaimStop`, also after a setup; `PoolStopIn`, inside `POOL`'s setup that this run calls, only in `cold` and only before 2028. `ClaimStop` classifies a stop by its address and
by RDI. It names neither the call that went there nor the cause.

**What `FirstLaunch` excludes**: in the run from `execute_once`'s call at `m` to the launch, no earlier state meets `PastSeed`, which has its facts and not only an address. It does not say that
2006 was not reached before, nor that `m` is the first arrival at `execute_once`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (Runs RunsBy StopsIn EndsIn PoolInitIn SetupStopIn SetupStopOf SetupsEnd callOrStop_tied eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet WarmJoin ColdJoin joins_of_launch)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- **The stops after the launch, but those of `POOL`'s setup**, classified by the address and by RDI. No clause names the call that went there, or the cause:

- `alloc`: one of the entries for a failed allocation, `raw_vec::handle_error` only with RDI not `0`;
- `overflow`: `raw_vec::handle_error` with RDI `0`, its code for a capacity overflow: an internal failure;
- `unwind`: `resume_unwind`: an internal failure. -/
inductive ClaimStop [Host] (st : MachineState) : Prop
  | alloc (stop : ProverAsm.Statement.AtAllocFailure st ∧ ProverAsm.Runtime.AbortStop st)
  | overflow (pc : st.pc = Kraken.label! rawVecHandleErrorLabel) (rdi : reg st.data .rdi = 0)
  | unwind (pc : st.pc = Kraken.label! resumeUnwindLabel)

/-- **An end inside `POOL`'s setup** that the run from `s0` calls: `st` itself is in `Ep`. The setup has its trusted contract at a stack of at least the library's. That contract
permits each entry of `stopEntries`: a failed thread creation, and internal panics too. -/
def PoolStopOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop :=
  ∃ Si, rt.budget ≤ Si ∧ PoolInitSpec rt Si tb off ∧ ∃ σ T, EndsIn Ep (Kraken.label! poolInitLabel) (PoolInitPre rt Si σ T tb off)
    (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt Si off σ T m m' σ' p wp) ∧ m'.df = false) s0 st

/-- **`PoolStopOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev PoolStopIn [Host] (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop :=
  PoolStopOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb off s0) rt tb off s0 st

/-- **What the three arms share**: the call of `execute_once` at `m`, its call `c` of `segments::run`, and the run from there to a launch, at `st`, of the pass from `s`, with no state of
`PastSeed` before `st` in the run from `m`. -/
structure FirstLaunch [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : Input) (m : MachineData)
    (c : SegRun.Top.Ctx) (s : WalkState GPow) (st : MachineState) : Prop where
  call : ∃ program bl0 σ0 m0 bl, OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m ∧ RunCall b.rt tb off S ks x program m c ∧
    RunsBy Host.exe (PastSeed b tb off S k ks ke x program σ0 true m) ⟨m, Kraken.label! executeOnceLabel⟩ st
  runs : Runs Host.exe ⟨c.m0, Host.addrOf c.k⟩ st
  bounds : LoopBy s

/-- **The ends of the run** from Prove's entry `b`: the three arms, by the pool's state at the call of `execute_once` and at the launch, with the join, or one of the other arms of `SegCutEnd`, word for word:
`none`, `serial`, `inside`, `final`, `startup`. -/
inductive SegJoinEndOf [CallShape] [Host] (Et Ep : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : Input) (st : MachineState) : Prop
  | kept {m : MachineData} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n Sc : Nat} (at_ : FirstLaunch b tb off S k ks ke Hm x m c s st)
      (pool : 2 ≤ c.threads → ¬ PoolUninit m.dmem) (room : b.rt.budget + 6128 ≤ Sc) (join : WarmJoin ClaimStop off Sc c s t yp p n st)
  | planned {m : MachineData} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n Sc : Nat} (at_ : FirstLaunch b tb off S k ks ke Hm x m c s st)
      (two : 2 ≤ c.threads) (pool : PoolUninit m.dmem) (room : b.rt.budget + 6128 ≤ Sc) (join : WarmJoin ClaimStop off Sc c s t yp p n st)
  | cold {m : MachineData} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} (at_ : FirstLaunch b tb off S k ks ke Hm x m c s st)
      (join : ColdJoin ClaimStop (PoolStopOf Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩) off c s t yp p n st)
  | none {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {m : MachineData}
      {c : SegRun.Top.Ctx} (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m) (at_ : RunCall b.rt tb off S ks x program m c)
      (runs : Runs Host.exe ⟨c.m0, Host.addrOf c.k⟩ st)
      (first : RunsBy Host.exe (PastSeed b tb off S k ks ke x program σ0 true m) ⟨m, Kraken.label! executeOnceLabel⟩ st) (ret : AtRet c st)
  | serial {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {m : MachineData}
      (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl false m)
      (first : RunsBy Host.exe (PastSeed b tb off S k ks ke x program σ0 false m) ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (at_ : SerialSeed b.rt S k ks ke x program σ0 m st)
  | inside {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {seg : Bool}
      {m : MachineData} (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl seg m)
      (early : RunsBy Host.exe (PastSeed b tb off S k ks ke x program σ0 seg m) ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (stop : AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
  | final (end_ : ReturnK C₀ b tb x st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **`SegJoinEndOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev SegJoinEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : Input) (st : MachineState) : Prop :=
  SegJoinEndOf (TopologyInitEnd AtStop) (PoolStops b tb off) C₀ b tb off S k ks ke Hm x st

end

public section

/-- **Each stop of a claim has its name.** -/
theorem claimStop_of [Host] {st : MachineState} (h : JoinStop st) : ClaimStop st := by
  rcases h with h | h
  · by_cases h0 : st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 0
    · exact .overflow h0.1 h0.2
    · exact .alloc (allocFailure_abort h fun hpc hr ↦ h0 ⟨hpc, hr⟩)
  · exact .unwind h

/-- **`POOL`'s setup with its ends inside the run from `s0`.** -/
theorem poolInit_tied [Host] {Et Ep : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {off Si : Nat} {s0 : MachineState} (hN : SetupsEnd Et Ep rt tb off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off)
    (hS : rt.budget ≤ Si) (h : PoolInitSpec rt Si tb off) : PoolInitIn (fun st ↦ PoolStopOf Ep rt tb off s0 st ∨ ¬ Runs Host.exe s0 st) rt Si tb off :=
  fun σ T ↦ callOrStop_tied (hN.pool hS h (hdk.up hS).pool σ T) fun _ h1 ↦ ⟨Si, hS, h, σ, T, h1⟩

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`prove_to_segjoin_ends`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtOwnOnce`. -/
theorem prove_to_segjoin_ends_or {E' : MachineState → Prop} {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ SegJoinEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x st ∨ E' st ∧ RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  refine (prove_to_segcuts_ends_or hN (C₀ := C₀) hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex).mono fun st h ↦ h.imp_left fun h ↦ ?_
  cases h with
  | @cuts program bl0 σ0 m0 bl m c s t yp p n A C hr hs first h =>
    obtain ⟨Sc', L1, F⟩ := C.libs
    have hr' : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st := ((A.runs.trans A.reach).trans C.runs).trans hr
    have at_ : FirstLaunch b tb off S k ks ke (callMem tb M _) x m c s st := ⟨⟨program, bl0, σ0, m0, bl, A, C, first⟩, hr, hs⟩
    have room : b.rt.budget + 6128 ≤ Sc' := C.rt ▸ F.claimRoom
    rcases joins_of_launch (Setup := fun st ↦ PoolStopOf Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) L1 F hs (fun _ Si hS h ↦ by
        rw [C.rt] at hS
        rw [C.rt, C.tls] at h ⊢
        exact poolInit_tied hN B.df hS h) h.1 with h | h
    · by_cases hu : 2 ≤ c.threads ∧ PoolUninit m.dmem
      · exact .planned at_ hu.1 hu.2 room (h.mono fun _ ↦ claimStop_of)
      · exact .kept at_ (fun h2 hx ↦ hu ⟨h2, hx⟩) room (h.mono fun _ ↦ claimStop_of)
    · exact .cold at_ (h.tied (fun _ ↦ claimStop_of) hr')
  | none A C hr first h => exact .none A C hr first h
  | serial A first h => exact .serial A first h
  | inside A early h => exact .inside A early h
  | final h early => exact .final h early
  | startup h early => exact .startup h early

/-- **`prove_to_segjoin`, where the two setups end in `Et` and `Ep` only** (`hN`). -/
theorem prove_to_segjoin_ends {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegJoinEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_segjoin_ends_or (E' := fun _ ↦ False) (C₀ := C₀) hN hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hex).mono
    fun _ h ↦ h.resolve_right (·.1)

/-- **From `leanvm_prover_prove`'s entry to the completed events of the first dispatch**: one of the ends of `SegJoinEnd`. The premises are those of `prove_to_seed_own`. -/
theorem prove_to_segjoin
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegJoinEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_to_segjoin_ends .wide hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex

end

#guard_axioms claimStop_of
#guard_axioms poolInit_tied
#guard_axioms prove_to_segjoin_ends_or
#guard_axioms prove_to_segjoin_ends
#guard_axioms prove_to_segjoin

end ProverX64V3Clmul.Execute.ExecOnce
