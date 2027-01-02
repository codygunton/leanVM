module

public import ProverX64V3Clmul.Execute.SegRun.Top.EachPass
public import ProverX64V3Clmul.Execute.SegRun.Top.SegJoinEntry
public import ProverX64V3Clmul.Execute.SegRun.Top.SegPasses
public import ProverX64V3Clmul.Execute.SegRun.Top.SegRunAtOnce
public import ProverX64V3Clmul.Execute.SegRun.Top.RunFits
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverX64V3Clmul.Execute.SegRun.Top.JoinEvents
import ProverX64V3Clmul.Execute.SegRun.Top.LimitStops
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# Each pass of `segments::run` in one given execution, with the library of its call (x86-64)

**`segRun_each_lib`**: `segRun_each`, whose text does not have the contracts of the call `c` that runs at the pass. The proof is the same.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState interpMark)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SizesBy Walk body body_det execDriver execInterp segMachine)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.WalkMem (WalkMemPost WalkMemPre)

public section

variable [Host] {r : Nat → MachineState} {Stop Setup : MachineState → Prop} {c e : Ctx} {s x : WalkState GPow} {off S Sd i : Nat} {tls cell : BitVec 64} {st : MachineState}

/-- **`segRun_each`, with the library of the call that runs at each pass** (`CallLib`, `LaunchLib`): each pass of the model's run in the execution `r`, or a stop, which may also be later than the pass's head. `U`: the pool was not set up; only then a setup's stops are asked for. -/
theorem segRun_each_lib [WalkMem.SitesLaw] {U : Prop} {S0 k : Nat} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hi : r i = ⟨e.m0, Host.addrOf e.k⟩) (hp : Merge.MergePlaced) (hR : LibSpecs e.rt e.rt.budget) (hf : RunFits e.plan e.x0) (hk : FewKit e.K)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hpre : Leave.StartPre e) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S) (hpool : PoolRest e e.σ0 e.tb0 e.bl0 e.m0.dmem) (hx : LoopBy e.x0) (hx' : ShortBy e.x0)
    (hU : e.E.writes e.m0 (addrOf poolLabel) → U) (h1 : ∀ st, AllocAbort st → Stop st) (h2 : U → PoolEnds Stop e.rt (e.σ0.tls 0) off)
    (hset : U → ∀ Si, e.rt.budget ≤ Si → PoolInitSpec e.rt Si (e.σ0.tls 0) off → PoolInitIn Setup e.rt Si (e.σ0.tls 0) off) (hn : PassHead e.plan e.threads e.x0 k s) :
    ∃ j, i ≤ j ∧ (Stop (r j) ∨ ∃ c, Later e c ∧ CallLib c (e.σ0.tls 0) cell off Sd ∧ LaunchLib c off S ∧ (c.E.writes c.m0 (addrOf poolLabel) → U) ∧ PassOnTrace Setup off r c s j) := by
  have so := Leave.Sofar.entry hpre
  let G (c : Ctx) : Prop := Calls e (e.σ0.tls 0) cell off Sd S c ∧ (c.E.writes c.m0 (addrOf poolLabel) → U)
  have cold : ∀ {c I P σ σ1 line lv tb d d1}, G c → ColdStart I c P σ σ1 off line lv tb d d1 → G (coldCtx c P σ1 (coldLines line) lv tb d1) := fun h K ↦
    ⟨⟨K.later h.1.1 so.apart fun _ hb ↦ so.live_of_lv hb, h.1.2.1.cold K, h.1.2.2.cold K⟩, fun _ ↦ h.2 (K.writes _ (.inl (.inl (.inl (inRange_self (by decide))))))⟩
  have stops : ∀ {c}, G c → Prep.ClaimRuns AllocAbort c S ∧ RunStops Stop c := fun h ↦
    KitStops.narrow (off := off) (Sc := S) hp hR hf h1 _ _ _ _ (h.1.1.kit ▸ hk) h.1.1.rt h.1.1.plan h.1.1.start h.1.2.1 h.1.2.2
  have hL : ∀ {c}, G c → CallLib c (e.σ0.tls 0) cell off Sd := fun h ↦ h.1.2.1
  have hF : ∀ {c}, G c → LaunchLib c off S := fun h ↦ h.1.2.2
  have hset2 : ∀ {c}, G c → c.E.writes c.m0 (addrOf poolLabel) → PoolEnds Stop c.rt (e.σ0.tls 0) off := fun h hw ↦ by rw [h.1.1.rt]; exact h2 (h.2 hw)
  have J : Joins G (fun s ↦ LoopBy s ∧ ShortBy s) Stop := joins_of_at Prep.allocAbort_ok (fun _ h ↦ h) (fun h ↦ (stops h).1) hL hF (fun _ (h : LoopBy _ ∧ ShortBy _) ↦ h.1) cold h1 hset2
  have R : Turns G (fun s ↦ LoopBy s ∧ ShortBy s) Stop := turns_of_joins_at hL J (fun _ h ↦ h) fun h ↦ (stops h).2
  have hG : ∀ {c}, G c → PassLib c := fun h ↦ .of_join h.1.2.1.code h.1.2.1.join h.1.2.1.merge.memcpy h.1.2.1.drop
  -- the head at the model's state
  have head : Eventually (step1 Host.exe) (fun st ↦ Stop st ∨ ∃ c, G c ∧ (LoopBy s ∧ ShortBy s) ∧ Face44 c s st) ⟨e.m0, Host.addrOf e.k⟩ := by
    induction hn with
    | first =>
      exact (segRun_head L.code hpre L.join.lib.layout hc hS L.finish.tls.symm hpool).mono fun st ⟨σ, h, _⟩ ↦
        .inr ⟨e, ⟨⟨.refl hpre.table.1, L, F⟩, hU⟩, ⟨hx, hx'⟩, [], e.bl0, σ, e.tb0, h⟩
    | next before walk pass ih =>
      refine ih.bind fun st1 h ↦ ?_
      rcases h with h | ⟨c, hc, hs, h⟩
      · exact .done _ (.inl h)
      refine (pass_model hG R (fun _ ↦ bounds_keep) hc hs h).mono fun st2 h ↦ ?_
      rcases h with h | ⟨c', hc', -, hl⟩ | ⟨c', y', w', hc', hw', hb', hs', h⟩
      · exact .inl h
      · rw [LastPass, hc'.1.1.plan, hc'.1.1.num] at hl
        exact absurd pass (hl _ _ walk)
      · rw [hc'.1.1.plan] at hw' hb'
        rw [hc'.1.1.num] at hb'
        cases Walk.det walk hw'
        cases body_det pass hb'
        exact .inr ⟨c', hc', hs', h⟩
  obtain ⟨j, hj, h | ⟨c, hc, hs, h⟩⟩ := head.along_trace hr hbase hi
  · exact ⟨j, hj, .inl h⟩
  obtain ⟨⟨hla, L1, F1⟩, hw⟩ := hc
  have hf1 : RunFits c.plan c.x0 := by rw [hla.plan, hla.start]; exact hf
  have hk1 : FewKit c.K := hla.kit ▸ hk
  have hN := KitStops.narrow (Stp := AllocAbort) (off := off) (Sc := S) hp (by rw [hla.rt]; exact hR : LibSpecs c.rt c.rt.budget) hf1 fun _ h ↦ h
  have hcont : Cont c s := h.elim fun _ ⟨_, _, _, h⟩ ↦ h.cont
  obtain ⟨_, hps⟩ := F1.closure
  refine ⟨j, hj, .inr ⟨c, hla, L1, F1, hw, pass_onTrace hr hbase L1 F1 (fun _ h ↦ (hN c _ _ _ hk1 rfl rfl rfl L1 F1).2.serial hcont h) (hN c _ _ _ hk1 rfl rfl rfl L1 F1).1
    (fun P σ1 l lv tb d1 F' ↦ Prep.claimRuns_narrow (c := coldCtx c P σ1 l lv tb d1) hps F'.code F1.claimRoom F1.table (WalkMem.BareKit.short hk1.1) hk1.2 hf1.room) (fun σ1 pn ↦ Prep.claimRuns_narrow (c := c.rebase σ1 pn) hps F1.code F1.claimRoom F1.table (WalkMem.BareKit.short hk1.1) hk1.2 hf1.room) ?_ hs.1 hs.2 h⟩⟩
  intro h' Si hSi hsp
  rw [hla.rt] at hSi
  rw [hla.rt, hla.main] at hsp ⊢
  exact hset (hw h') Si hSi hsp

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_each_lib
