module

public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinAtRun
public import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverAsm.Heavy

/-!
# The run from Prove's entry to the workers' join, for each set of the claims' stops (x86-64)

- `SegJoinEndIn Claim`: the ends of the run, with the stops of the claims in `Claim`. Where these are in `ClaimStop`, they are ends of `SegJoinEnd` (`SegJoinEndIn.wide`);
- **`prove_to_segjoin_at`**: `prove_to_segjoin` for each stop set `J` that the claims of this run's calls have (`KitStops`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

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
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet WarmJoin ColdJoin FewKit KitStops joins_of_launch_at)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

@[expose] public section

/-- **The ends of the run** from Prove's entry `b`, as `SegJoinEnd`, with the stops of the claims in `Claim`. -/
inductive SegJoinEndIn [Host] (Claim : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx)
    (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : Input) (st : MachineState) : Prop
  | kept {m : MachineData} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n Sc : Nat} (at_ : FirstLaunch b tb off S k ks ke Hm x m c s st)
      (pool : 2 ≤ c.threads → ¬ PoolUninit m.dmem) (room : b.rt.budget + 6128 ≤ Sc) (join : WarmJoin Claim off Sc c s t yp p n st)
  | planned {m : MachineData} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n Sc : Nat} (at_ : FirstLaunch b tb off S k ks ke Hm x m c s st)
      (two : 2 ≤ c.threads) (pool : PoolUninit m.dmem) (room : b.rt.budget + 6128 ≤ Sc) (join : WarmJoin Claim off Sc c s t yp p n st)
  | cold {m : MachineData} {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} (at_ : FirstLaunch b tb off S k ks ke Hm x m c s st)
      (join : ColdJoin Claim (PoolStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩) off c s t yp p n st)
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
      (stop : AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
  | final (end_ : ReturnK C₀ b tb x st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **They are ends of `SegJoinEnd`**, where each stop in `Claim` is one of `ClaimStop`. -/
theorem SegJoinEndIn.wide {Claim : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop} {st : MachineState} (hc : ∀ st, Claim st → ClaimStop st)
    (h : SegJoinEndIn Claim C₀ b tb off S k ks ke Hm x st) : SegJoinEnd C₀ b tb off S k ks ke Hm x st := by
  cases h with
  | kept at_ pool room join => exact .kept at_ pool room (join.mono hc)
  | planned at_ two pool room join => exact .planned at_ two pool room (join.mono hc)
  | cold at_ join => exact .cold at_ (join.mono hc)
  | none call at_ runs first ret => exact .none call at_ runs first ret
  | serial call first at_ => exact .serial call first at_
  | inside call early stop => exact .inside call early stop
  | final end_ early => exact .final end_ early
  | startup stop early => exact .startup stop early

/-- **From `leanvm_prover_prove`'s entry to the completed events of the first dispatch**, with the stops of the claims in `J`. The premises are those of `prove_to_segjoin`, and
`hJ'`: the claims of the calls with this run's plan and first state stop only in `J`. -/
theorem prove_to_segjoin_at {J : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The claims' stops. The call's other stops are not named here.
    (hJ : StopsOk J)
    (hJ' : ∀ {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit},
      ProverX64V3Clmul.Shim.StartProgram x program → SerialRun x program m1 y es → ∀ Sc, KitStops FewKit J (fun _ ↦ True) b.rt off Sc
        (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (SegJoinEndIn J C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  refine (prove_to_segcuts (C₀ := C₀) hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex).mono fun st h ↦ ?_
  cases h with
  | @cuts program bl0 σ0 m0 bl m c s t yp p n A C hr hs first h =>
    obtain ⟨Sc', L1, F⟩ := C.libs
    have hr' : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st := ((A.runs.trans A.reach).trans C.runs).trans hr
    have at_ : FirstLaunch b tb off S k ks ke (callMem tb M _) x m c s st := ⟨⟨program, bl0, σ0, m0, bl, A, C, first⟩, hr, hs⟩
    have room : b.rt.budget + 6128 ≤ Sc' := C.rt ▸ F.claimRoom
    -- the claims' stops, of `c` and of the call after a setup
    obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
    have hT := hJ' A.made hser Sc'
    rw [← C.plan, ← C.seed, ← C.rt] at hT
    obtain ⟨R', hK, hn⟩ := C.kit
    have hK : FewKit c.K := hK ▸ ⟨tightKit_bare R', hn⟩
    rcases joins_of_launch_at (Setup := fun st ↦ PoolStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hJ
      (hT c _ _ _ hK rfl rfl rfl L1 F).1 (fun K ↦ (hT (SegRun.Top.coldCtx c _ _ _ _ _ _) _ _ _ hK rfl rfl rfl (L1.cold K) (F.cold K)).1) L1 F hs (fun Si hS h ↦ by
        rw [C.rt] at hS
        rw [C.rt, C.tls] at h ⊢
        exact poolInit_tied .wide B.df hS h) h.1 with h | h
    · by_cases hu : 2 ≤ c.threads ∧ PoolUninit m.dmem
      · exact .planned at_ hu.1 hu.2 room h
      · exact .kept at_ (fun h2 hx ↦ hu ⟨h2, hx⟩) room h
    · exact .cold at_ (h.tied (fun _ h ↦ h) hr')
  | none A C hr first h => exact .none A C hr first h
  | serial A first h => exact .serial A first h
  | inside A early h => exact .inside A early h
  | final h early => exact .final h early
  | startup h early => exact .startup h early

end

#guard_axioms SegJoinEndIn.wide
#guard_axioms prove_to_segjoin_at

end ProverX64V3Clmul.Execute.ExecOnce
