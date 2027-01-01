import ProverX64V3Clmul.Execute.ExecOnce.SegJoinAtRun
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Worker.Top
import ProverAsm.Heavy

/-!
# C6.18: the worker of a dispatch, and the dispatch from its launch to its join

`SegmentWorker`: the placed worker leaves its segment in its slot; from the launch (directive 2006) every run comes to the join (2131) with the model's segments, or to a stop.

**No example of a state at the launch is shown.** `Runtime.Witness.Joint.c618_host_joint` shows the premises on the host together.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy CallLib LaunchLib)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- C6.18 (`segments.rs::dispatch`). First the worker itself, in a run `E` that owns what it takes (`On`). Then the dispatch, from the launch (2006) to the join (2131): output `i` holds the
model's segment `i`, with its events, cursors and stop (`EventsJoined`), and the steps `es` and the outputs' array at `ob` are those of the launch.
The join is of the call `c'` that goes on: `c`, or, where this dispatch set the pool up, `c` from the setup's end on. So the entry's `SegRunPre` is no premise: it is false of a
later pass of such a call.
The stops: a failed allocation; and, only where the call may set the pool up, a stop inside that setup, in the run from this launch. Each segment has room for its lists and the program
has no long text: without that a claim could also panic, and `resume_unwind` would be an end.
The premises on the host are shown to hold together (`c618_host_joint`), but no state at the launch is: no cheap one is known. The recorded runs of the keccak and the recursion program come to this place.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def SegmentWorker [Host] (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) (cell : BitVec 64) (off S Sd : Nat) : Prop :=
  (∀ (kw : Nat) (w : SegRun.Worker.Call GPow) (E : RunCfg), Placed ExecuteRunClosure0.code kw → w.Entry → SegRun.WorkerRoom w.plan w.s w.p w.bs w.m0 →
    SegRun.Worker.On E w → (SegWalk.AnyStop E ∨ ∀ i, WalkRoom w.plan (w.x0 i)) → SegRun.Worker.Callees E w.K w.rt w.S →
    Eventually E.tr (SegRun.Worker.Q E w) ⟨w.m0, Kraken.label! ExecuteRunClosure0.entryLabel⟩) ∧
  (CallLib c (c.σ0.tls 0) cell off Sd → LaunchLib c off S → WalkMem.ShortKit c.K → SegWalk.NoLong c.K.reads →
    (∀ (x : WalkState GPow) (p : Prediction Arg) (bs : List Nat) (i : Nat), WalkRoom c.plan (segInit x p bs i)) →
    ∀ (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState), LoopBy s → AtLaunch c s t yp p n st →
      ∃ (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64),
        LaunchedAt c s t yp p n es bl own σ tb ob st ∧
        Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨
          (c.E.writes c.m0 (addrOf poolLabel) ∧ ExecOnce.PoolStopIn c.rt (c.σ0.tls 0) off st out) ∨
          ∃ c', GoesOn c off c' ∧ EventsJoined c' s t yp p n es ob out) st)

theorem SegmentWorker_holds [Host] (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) (cell : BitVec 64) (off S Sd : Nat) : SegmentWorker c cell off S Sd := by
  refine ⟨fun kw w E hp he hr hρ hl hc ↦ SegRun.Worker.worker_run hp he hr hρ hl hc, fun L F hk hn hw s t yp p n st hs h ↦ ?_⟩
  obtain ⟨ks, hps⟩ := F.closure
  have n1 : Prep.ClaimRuns AllocAbort c S := Prep.claimRuns_narrow hps F.code F.claimRoom F.table hk hn hw
  rcases joins_of_launch_at_call (W := fun _ ↦ True)
      (Setup := fun out ↦ (c.E.writes c.m0 (addrOf ProverAsm.Runtime.poolLabel) ∧ ExecOnce.PoolStopIn c.rt (c.σ0.tls 0) off st out) ∨ ¬ ProverX64V3Clmul.DispKit.Runs Host.exe st out)
      Prep.allocAbort_ok n1
      (fun {I P σ σ1 line lv tb d d1} K ↦ Prep.claimRuns_narrow (c := coldCtx c P σ1 (coldLines line) lv tb d1) hps (F.cold K).code F.claimRoom F.table hk hn hw) L F hs
      (fun hwr Si hS hsp hen ↦ ProverX64V3Clmul.DispKit.PoolInitIn.of_true fun σ T ↦ ProverX64V3Clmul.DispKit.callOrStop_tied (ProverX64V3Clmul.DispKit.SetupsEnd.wide.pool hS hsp hen σ T)
        fun _ h1 ↦ ⟨hwr, Si, hS, hsp, σ, T, h1⟩) h with h | h
  · obtain ⟨es, bl, own, σ, tb, ob, h1, -, -, -, h⟩ := h
    exact ⟨es, bl, own, σ, tb, ob, h1, h.mono fun _ h ↦ h.imp_right fun h ↦ .inr ⟨c, .inl rfl, h⟩⟩
  · obtain ⟨es, bl, own, σ, tb, ob, h1, -, I, line, -, -, -, h⟩ := h.join
    refine ⟨es, bl, own, σ, tb, ob, h1, (ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).bind fun warm ⟨h, hr⟩ ↦ ?_⟩
    rcases h with h | ⟨P, σ1, -, K, h⟩
    · exact .done _ (.inr (.inl (h.resolve_right fun hn ↦ hn hr)))
    · exact h.mono fun _ h ↦ h.imp_right fun h ↦ .inr ⟨_, .inr ⟨I, P, σ, σ1, line, _, tb, _, _, K, rfl⟩, h⟩


#guard_axioms SegmentWorker_holds

end Deployment.C6.Target
