module

public import ProverX64V3Clmul.Execute.SegRun.Top.SegCuts
import ProverAsm.Model.Segments.LoopsDet
import ProverAsm.Heavy

/-!
# Each pass of `segments::run`'s loop, by the model's passes (x86-64)

- `PassHead plan threads x0 n s`: the model's run from `x0` has its pass `n` (from `0`) at the state `s`;
- `pass_model`: a pass from the loop's head: back at the head at the state that the model's pass gives; or at the epilogue, where the model's pass does not go on (`LastPass`); or at a stop;
- `PassAt`: the machine is at the loop's head for the pass from `s`. From there, if the model's pass has a dispatch, the run comes to its launch, with the cuts after it (`DispatchCuts`:
  the join, `finish`'s entry); if the model's pass does not go on, it comes to the epilogue;
- **`segRun_pass`**: from `segments::run`'s entry the run comes to each pass of the model's run, or to a stop.

So each launch that the model's run has is reached, the later ones too, unless the run is at a stop before. The stops are the caller's set `Stop`: it has those of the dispatches' claims
(`JoinStop`) and of the pool's setup (`SetupStops`). An early end is no other way out: the code is at the epilogue only in the model's last pass.

**Not stated**: how many passes the model's run has, or that it ends; the walks inside a pass, but the first (`head_walk`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Walk prep reach body body_det execDriver execInterp segMachine)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial

@[expose] public section

/-- **The model's run from `x0` has its pass `n` at the state `s`**: `n` passes that went on, each by `continue` or by a merged dispatch. -/
inductive PassHead (plan : Plan) (threads : Nat) (x0 : WalkState GPow) : Nat → WalkState GPow → Prop
  | first : PassHead plan threads x0 0 x0
  | next {n : Nat} {s y w : WalkState GPow} (before : PassHead plan threads x0 n s) (walk : Walk (execInterp plan) .first s (.ok (true, y)))
      (pass : body (execDriver plan) (segMachine plan) threads y (.cont w)) : PassHead plan threads x0 (n + 1) w

/-- **At the loop's head (44) for the pass from `s`** of the call `e`, as the call `c'` that runs then, with its callees' contracts (which `joins_of_launch` takes, for the outputs' slots
at the join), and from there on:

- `launch`: where the model's pass dispatches `p`, its launch (2006) with the cuts after it, or a stop;
- `last`: where the model's pass does not go on, the epilogue, or a stop. -/
def PassAt [Host] (Stop : MachineState → Prop) (off : Nat) (e : Ctx) (s : WalkState GPow) (st : MachineState) : Prop :=
  ∃ c', Later e c' ∧ (∃ tls cell Sd S, CallLib c' tls cell off Sd ∧ LaunchLib c' off S) ∧ LoopBy s ∧ Face44 c' s st ∧
    (∀ (t v : WalkState GPow) (p : Prediction Arg) (n : Nat), Walk (execInterp c'.plan) .first s (.ok (true, t)) →
      prep (execDriver (T := GPow) c'.plan) c'.threads t (.ready p n v) →
      Eventually (step1 Host.exe) (fun st' ↦ Stop st' ∨ DispatchCuts Stop off c' s t ((execDriver c'.plan).prepare v (reach p n)) p n st') st) ∧
    (LastPass c' s → Eventually (step1 Host.exe) (fun st' ↦ Stop st' ∨ ∃ c, Later e c ∧ AtRet c st') st)

end

public section

variable [Host] {G : Ctx → Prop} {I : WalkState GPow → Prop} {Stop : MachineState → Prop} {c e : Ctx} {s : WalkState GPow} {off S Sd : Nat} {tls cell : BitVec 64}
  {st : MachineState}

/-- **One pass by the model's**: back at the loop's head, at the state that the model's pass gives; or the epilogue, where the model's pass does not go on; or a stop. The call may be another one of `G` then. -/
theorem pass_model (hG : ∀ {c}, G c → PassLib c) (R : Turns G I Stop) (hI : ∀ {c}, G c → PassKeeps c I) (hc : G c) (hs : I s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stop st' ∨ (∃ c', G c' ∧ AtRet c' st' ∧ LastPass c' s) ∨ ∃ c' y w, G c' ∧ Walk (execInterp c'.plan) .first s (.ok (true, y)) ∧
      body (execDriver c'.plan) (segMachine c'.plan) c'.threads y (.cont w) ∧ I w ∧ Face44 c' w st') st := by
  refine (R.serial hc hs h).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨y, w, es', bl, σ, tb, hw, hq, h1⟩ | h1 | h1
  · refine (R.launch hc hs h1).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨c', t, yp, p, n, hc', es', bl, own, σ, tb, hD, hP⟩ | h2 | h2
    · have L := hG hc'
      obtain ⟨v, hpass, rfl⟩ := hD.pass
      refine (drops_head L.placed L.pre L.layout L.free L.cpy L.drop L.counts hD hP).mono fun st3 ⟨w, hdw, h3⟩ ↦ ?_
      have hb : body (execDriver c'.plan) (segMachine c'.plan) c'.threads t (.cont w) := ⟨_, hpass.prep, _, hdw, rfl⟩
      exact .inr (.inr ⟨c', t, w, hc', hpass.walk, hb, hI hc' hpass.walk hb hs, h3⟩)
    · exact .done _ (.inr (.inl h2))
    · exact .done _ (.inl h2)
  · exact .done _ (.inr (.inr ⟨c, y, w, hc, hw, ⟨_, hq, rfl⟩, hI hc hw ⟨_, hq, rfl⟩ hs, es', bl, σ, tb, h1⟩))
  · exact .done _ (.inr (.inl ⟨c, hc, h1⟩))
  · exact .done _ (.inl h1)

/-- **From `segments::run`'s entry to the pass `n` of the model's run**, for each `n` that it has: the loop's head at the model's state, with the pass from there (`PassAt`); or a stop.
The premises are those of `segRun_libs`. -/
theorem segRun_pass {S0 n : Nat} (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : SetupStops Stop e.rt tls off) (L : CallLib e tls cell off Sd) (F : LaunchLib e off S)
    (hpre : Leave.StartPre e) (hc : Contracts e.rt S0 tls cell off) (hS : S0 ≤ e.S) (hpool : PoolRest e e.σ0 e.tb0 e.bl0 e.m0.dmem) (hx : LoopBy e.x0) (hx' : ShortBy e.x0)
    (hn : PassHead e.plan e.threads e.x0 n s) :
    Eventually (step1 Host.exe) (fun st ↦ Stop st ∨ PassAt Stop off e s st) ⟨e.m0, Host.addrOf e.k⟩ := by
  have so := Leave.Sofar.entry hpre
  have J : Joins (Calls e tls cell off Sd S) (fun s ↦ LoopBy s ∧ ShortBy s) Stop :=
    joins_libs (I := fun s ↦ LoopBy s ∧ ShortBy s) so.apart (fun _ hb ↦ so.live_of_lv hb) (fun _ h ↦ h.1) h1 h2
  have R : Turns (Calls e tls cell off Sd S) (fun s ↦ LoopBy s ∧ ShortBy s) Stop := turns_of_joins (fun h ↦ h.2.1) J (fun _ h ↦ h) fun st h ↦ h1 st (.inl h)
  have hG : ∀ {c}, Calls e tls cell off Sd S c → PassLib c := fun h ↦ .of_join h.2.1.join h.2.1.merge.memcpy h.2.1.drop
  -- the head at the model's state
  have head : Eventually (step1 Host.exe) (fun st ↦ Stop st ∨ ∃ c, Calls e tls cell off Sd S c ∧ (LoopBy s ∧ ShortBy s) ∧ Face44 c s st) ⟨e.m0, Host.addrOf e.k⟩ := by
    induction hn with
    | first =>
      exact (segRun_head L.join.lib.placed hpre L.join.lib.layout hc hS L.finish.tls.symm hpool).mono fun st ⟨σ, h, _⟩ ↦
        .inr ⟨e, ⟨.refl hpre.table.1, L, F⟩, ⟨hx, hx'⟩, [], e.bl0, σ, e.tb0, h⟩
    | next before walk pass ih =>
      refine ih.bind fun st1 h ↦ ?_
      rcases h with h | ⟨c, hc, hs, h⟩
      · exact .done _ (.inl h)
      refine (pass_model hG R (fun _ ↦ bounds_keep) hc hs h).mono fun st2 h ↦ ?_
      rcases h with h | ⟨c', hc', -, hl⟩ | ⟨c', y', w', hc', hw', hb', hs', h⟩
      · exact .inl h
      · rw [LastPass, hc'.1.plan, hc'.1.num] at hl
        exact absurd pass (hl _ _ walk)
      · rw [hc'.1.plan] at hw' hb'
        rw [hc'.1.num] at hb'
        cases Walk.det walk hw'
        cases body_det pass hb'
        exact .inr ⟨c', hc', hs', h⟩
  refine head.mono fun st h ↦ h.imp_right fun ⟨c, hc, hs, h⟩ ↦ ⟨c, hc.1, ⟨_, _, _, _, hc.2⟩, hs.1, h, fun t v p n hw hp ↦ ?_, fun hl ↦ ?_⟩
  · -- the dispatch of the model's pass
    refine (pass_ready hc.2.1.join hc.2.1.walk hs.1.sizes hw hp h).bind fun st1 h1' ↦ ?_
    rcases h1' with h1' | ⟨es, bl, own, σ, tb, hR, hP⟩
    · exact .done _ (.inl (h1 _ (.inl h1'.1)))
    refine (cuts_of_ready h1 (fun _ ↦ hc.1.rt ▸ h2.poolEnds) hc.2.1 hc.2.2 hs.1 ⟨_, _, _, _, es, bl, own, σ, tb, hR, hP⟩).mono fun st2 h ↦ ?_
    rcases h with h | ⟨t', yp', p', n', h⟩
    · exact .inl (h1 _ (.inl h.1))
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hLa, -⟩ := id h.1
      obtain ⟨v', hv, rfl⟩ := hLa.pass
      cases Walk.det hw hv.walk
      cases ProverAsm.Model.Segments.prep_det hp hv.prep
      exact .inr h
  · refine (pass_model hG R (fun _ ↦ bounds_keep) hc hs h).mono fun st1 h ↦ ?_
    rcases h with h | ⟨c', hc', h, -⟩ | ⟨c', y', w', hc', hw', hb', -⟩
    · exact .inl h
    · exact .inr ⟨c', hc'.1, h⟩
    · rw [hc'.1.plan, ← hc.1.plan] at hw' hb'
      rw [hc'.1.num, ← hc.1.num] at hb'
      exact absurd hb' (hl _ _ hw')

/-- **The stops, tied to the run from `s0`.** -/
theorem PassAt.tied {Q : MachineState → Prop} {s0 : MachineState} (hr : Runs Host.exe s0 st) (h : PassAt (fun st ↦ Q st ∨ ¬ Runs Host.exe s0 st) off e s st) : PassAt Q off e s st := by
  obtain ⟨c', a, l, b, f, g1, g2⟩ := h
  refine ⟨c', a, l, b, f, fun t v p n hw hp ↦ ?_, fun hl ↦ ?_⟩
  · exact (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (g1 t v p n hw hp)).mono fun _ ⟨h, hr'⟩ ↦
      h.imp (·.resolve_right fun hn ↦ hn (hr.trans hr')) fun h ↦ h.tied (hr.trans hr')
  · exact (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (g2 hl)).mono fun _ ⟨h, hr'⟩ ↦ h.imp_left (·.resolve_right fun hn ↦ hn (hr.trans hr'))

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.pass_model
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_pass
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PassAt.tied
