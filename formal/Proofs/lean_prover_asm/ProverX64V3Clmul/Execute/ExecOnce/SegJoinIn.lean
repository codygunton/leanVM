module

public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinAtRun
public import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverAsm.Heavy

/-!
# The run from Prove's entry to the workers' join, for each set of the claims' stops (x86-64)

- `SegJoinEndIn Claim`: the ends of the run, with the stops of the claims in `Claim`, and a call of `segments::run` with few shared reads (`RunCallTight`);
- **`prove_to_segjoin_at`**: `prove_to_segjoin` for each stop set `J` that the claims of this run's calls have (`KitStops`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet WarmJoin ColdJoin FewKit KitStops joins_of_launch_at)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- **`FirstLaunch`, the call with few shared reads** (`RunCallTight`). -/
structure FirstLaunchTight [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : Input) (m : MachineData)
    (c : SegRun.Top.Ctx) (s : WalkState GPow) (st : MachineState) : Prop where
  call : ∃ program bl0 σ0 m0 bl, OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m ∧ RunCallTight b.rt tb off S ks x program m c ∧
    RunsBy Host.exe (PastSeedTight b tb off S k ks ke x program σ0 true m) ⟨m, Kraken.label! executeOnceLabel⟩ st
  runs : Runs Host.exe ⟨c.m0, Host.addrOf c.k⟩ st
  bounds : LoopBy s

/-- **The ends of the run** from Prove's entry `b`, as `SegJoinEnd`, with the stops of the claims in `Claim`, and the call with few shared reads. "None came before" is said of the states with
such a call (`PastSeedTight`), so these are not ends of `SegJoinEnd`. -/
inductive SegJoinEndIn [CallShape] [Host] (Claim : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx)
    (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : Input) (st : MachineState) : Prop
  | kept {m : MachineData} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n Sc : Nat} (at_ : FirstLaunchTight b tb off S k ks ke Hm x m c s st)
      (pool : 2 ≤ c.threads → ¬ PoolUninit m.dmem) (room : b.rt.budget + 6128 ≤ Sc) (join : WarmJoin Claim off Sc c s t yp p n st)
  | planned {m : MachineData} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n Sc : Nat} (at_ : FirstLaunchTight b tb off S k ks ke Hm x m c s st)
      (two : 2 ≤ c.threads) (pool : PoolUninit m.dmem) (room : b.rt.budget + 6128 ≤ Sc) (join : WarmJoin Claim off Sc c s t yp p n st)
  | cold {m : MachineData} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} (at_ : FirstLaunchTight b tb off S k ks ke Hm x m c s st)
      (join : ColdJoin Claim (PoolStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩) off c s t yp p n st)
  | none {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {m : MachineData}
      {c : SegRun.Top.Ctx} (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m) (at_ : RunCallTight b.rt tb off S ks x program m c)
      (runs : Runs Host.exe ⟨c.m0, Host.addrOf c.k⟩ st)
      (first : RunsBy Host.exe (PastSeedTight b tb off S k ks ke x program σ0 true m) ⟨m, Kraken.label! executeOnceLabel⟩ st) (ret : AtRet c st)
  | serial {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {m : MachineData}
      (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl false m)
      (first : RunsBy Host.exe (PastSeedTight b tb off S k ks ke x program σ0 false m) ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (at_ : SerialSeed b.rt S k ks ke x program σ0 m st)
  | inside {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {seg : Bool}
      {m : MachineData} (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl seg m)
      (early : RunsBy Host.exe (PastSeedTight b tb off S k ks ke x program σ0 seg m) ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (stop : AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
  | final (end_ : ReturnK C₀ b tb x st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`prove_to_segjoin_at`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtOwnOnce`. -/
theorem prove_to_segjoin_at_or {E' : MachineState → Prop} {J : MachineState → Prop}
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
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The claims' stops. The call's other stops are not named here.
    (hJ : StopsOk J)
    (hJ' : ∀ {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit},
      ProverX64V3Clmul.Shim.StartProgram x program → SerialRun x program m1 y es → ∀ Sc, KitStops FewKit J (fun _ ↦ True) b.rt off Sc
        (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ SegJoinEndIn J C₀ b tb off S k ks ke (callMem tb M t) x st ∨ E' st ∧ RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have run := prove_to_own (C₀ := C₀) hl hm hp hcd L hlk hxo B I hMx hρ (Sp := fun st ↦ AllocAbort st ∨ E' st) hstart
  refine (eventually_runsBy (R := AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) (fun _ h ↦ .inl h) run).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨hpc, program, bl0, σ0, m0, bl, seg, A⟩ | h | h
  rotate_left
  · exact .done _ (.inl (.final h hr))
  · exact .done _ (h.elim (fun h ↦ .inl (.startup h hr)) fun h ↦ .inr ⟨h, hr⟩)
  suffices h : Eventually (step1 Host.exe) (SegJoinEndIn J C₀ b tb off S k ks ke (callMem tb M t) x) st from h.mono fun _ ↦ .inl
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = Kraken.label! executeOnceLabel := hpc
  have hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! executeOnceLabel⟩ := hr.mono fun _ h ↦ h.elim
  obtain rfl := I.cellEq
  refine (eventually_runsBy (R := PastSeedTight b tb off S k ks ke x program σ0 seg m) (fun _ h ↦ .inr h)
    (past_of_own (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨b.m0, Host.addrOf b.k⟩)) hl hm hpl hks hke L B hge h1 h2 h3 I hv hex A hr)).mono fun st ⟨h, first⟩ ↦ ?_
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, c, hc, hr, h | ⟨s, t, yp, p, n, hs, h⟩⟩
  · exact .inside A first h
  · exact .serial A first h
  · exact .none A hc hr first h
  have C := hc.1
  obtain ⟨Sc', L1, F⟩ := C.libs
  have hr' : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st := ((A.runs.trans A.reach).trans C.runs).trans hr
  have at_ : FirstLaunchTight b tb off S k ks ke (callMem tb M _) x m c s st := ⟨⟨program, bl0, σ0, m0, bl, A, hc, first⟩, hr, hs⟩
  have room : b.rt.budget + 6128 ≤ Sc' := C.rt ▸ F.claimRoom
  -- the claims' stops, of `c` and of the call after a setup
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hT := hJ' A.made hser Sc'
  rw [← C.plan, ← C.seed, ← C.rt] at hT
  obtain ⟨R', hK, hn⟩ := hc.2
  have hK : FewKit c.K := hK ▸ ⟨tightKit_bare R', hn⟩
  rcases joins_of_launch_at (Setup := fun st ↦ PoolStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hJ
    (hT c _ _ _ hK rfl rfl rfl L1 F).1 (fun K ↦ (hT (SegRun.Top.coldCtx c _ _ _ _ _ _) _ _ _ hK rfl rfl rfl (L1.cold K) (F.cold K)).1) L1 F hs (fun _ Si hS h ↦ by
      rw [C.rt] at hS
      rw [C.rt, C.tls] at h ⊢
      exact poolInit_tied .wide B.df hS h) h with h | h
  · by_cases hu : 2 ≤ c.threads ∧ PoolUninit m.dmem
    · exact .planned at_ hu.1 hu.2 room h
    · exact .kept at_ (fun h2 hx ↦ hu ⟨h2, hx⟩) room h
  · exact .cold at_ (h.tied (fun _ h ↦ h) hr')

/-- **From `leanvm_prover_prove`'s entry to the completed events of the first dispatch**, with the stops of the claims in `J`. The premises are those of `prove_to_segjoin`, and
`hJ'`: the claims of the calls with this run's plan and first state stop only in `J`. -/
theorem prove_to_segjoin_at {J : MachineState → Prop}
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
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The claims' stops. The call's other stops are not named here.
    (hJ : StopsOk J)
    (hJ' : ∀ {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit},
      ProverX64V3Clmul.Shim.StartProgram x program → SerialRun x program m1 y es → ∀ Sc, KitStops FewKit J (fun _ ↦ True) b.rt off Sc
        (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (SegJoinEndIn J C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_segjoin_at_or (E' := fun _ ↦ False) (C₀ := C₀) hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hex hJ hJ').mono
    fun _ h ↦ h.resolve_right (·.1)

end

#guard_axioms prove_to_segjoin_at_or
#guard_axioms prove_to_segjoin_at

end ProverX64V3Clmul.Execute.ExecOnce
