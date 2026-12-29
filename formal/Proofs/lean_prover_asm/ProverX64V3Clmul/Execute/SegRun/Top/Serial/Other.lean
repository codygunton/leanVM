module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadBounds
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PartCounts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ReadyFor
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ShortBy
public import ProverX64V3Clmul.Runtime.FailStop

/-!
# `segments::run`'s serial part (x86-64): a pass without a dispatch

- `head_any`: any pass from the loop's head (44) to the return of the walk to iteration 2 (373), or its end before that;
- `pass_any`: any pass from the loop's head to the dispatch (1873), or its end: the loop's head, the epilogue (4843), or a stop;
- `other_pass`: a pass that the model does not dispatch comes back to the loop's head, or ends at the epilogue, or stops.

The model's state at the loop's head has its sizes within its steps (`SizesBy`, a part of `LoopBy`) and short streams (`ShortBy`).

`WalkFails`: `walk::<Mem>`'s contract with an error in the model: the run may then end at an allocation-failure entry. A stop of the pass is a failed allocation, or an
allocation-failure entry where this pass of the model gives an error (`PassErr`, `PassStop`), which is the run's error (`PassErr.run`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open ProverX64V3Clmul.Execute.WalkMem (WalkIn streams_reaches)

@[expose] public section

/-- **`walk::<Mem>` to any stop that its state permits (`WalkIn`)**: it returns with its postcondition, or an allocation fails, or the model's walk gives an
error and the machine is at an allocation-failure entry (`FailStop`). -/
def WalkFails [Host] (c : Ctx) : Prop :=
  ∀ (x : WalkState GPow) stop, WalkIn stop x → WalkFrom c x stop (FailStop (∃ e, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .error e))

/-- **The model's pass from `s` gives the error `e`**: in the walk to the marked stream, or in the walks before a dispatch. -/
def PassErr [Kraken.Labels] (c : Ctx) (s : WalkState GPow) (e : ProverAsm.Model.Execute.ExecError) : Prop :=
  Walk (execInterp c.plan) .first s (.error e) ∨
    ∃ y, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ prep (execDriver (T := GPow) c.plan) c.threads y (.exit (.err e))

/-- **The stops of the pass from `s`**: a failed allocation, or an allocation-failure entry where the pass gives an error. -/
def PassStop [Host] (c : Ctx) (s : WalkState GPow) : MachineState → Prop := FailStop (∃ e, PassErr c s e)

end

public section

variable [Host] {c : Ctx} {st : MachineState} {s x : WalkState GPow}

/-- **The pass's error is the run's.** -/
theorem PassErr.run {e : ProverAsm.Model.Execute.ExecError} (h : PassErr c s e) (hc : Cont c s) : c.Run' c.x0 (.error e) := by
  rcases h with hw | ⟨_, hw, hp⟩
  · exact hc _ (Loops.fault hw)
  · exact hc _ (Loops.err hw (body_of_exit hp))

/-- **A walk whose error is the pass's** stops at a stop of the pass. -/
theorem WalkFails.pass (W : WalkFails c) {stop : ProverAsm.Model.Segments.Stop} (hin : WalkIn (toExecStop stop) x)
    (h : ∀ e, Walk (execInterp c.plan) stop x (.error e) → PassErr c s e) : WalkFrom c x (toExecStop stop) (PassStop c s) :=
  fun σ es bl tb m hm ↦ (W x _ hin σ es bl tb m hm).mono fun _ h' ↦ h'.imp_right fun h' ↦ h'.imp fun ⟨e, he⟩ ↦ ⟨e, h e (walk_error he)⟩

/-- **Any pass from the loop's head** (44) to the return of the walk to iteration 2 (373), or to its end. -/
theorem head_any (G : Lib c) (W : WalkFails c) (hz : SizesBy s) {es' : List ProverAsm.Model.Trace.Emit} {bl : List ProverAsm.Statement.TranscriptTier.Region}
    {σ : RtState} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} (h : Head c s es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ Two373 c s es' st' ∨ AtHead c s st' ∨ AtRet c st' ∨ PassStop c s st') st := by
  have hcl : s.1.Clean := (going_of_pre h.pre).go.counts.2
  refine (head_next G.placed G.pre G.layout (W.pass (stop := .first) (.first hz) fun _ he ↦ .inl he) G.pre.table.1 h).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨it, g, hit, h1⟩
  · exact .done _ (.inr (.inr (.inr h1)))
  obtain rfl : it = itOf c := hit
  refine (w1_next G.placed G.layout h.cont h.contE hcl rfl h1).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨y, bl2, σ2, tb2, h2⟩
  · exact .done _ (.inr (.inr (.inl h2.1)))
  have hwk := h2.walk
  have hwf := h.pre.planWF
  have hsy := (going_of_pre h.pre).go.streams.trans_eq (streams_reaches hwk.reaches).symm
  have hzy := hz.reaches hwk.reaches
  refine (mark_next G.placed G.pre G.layout (fun mk hm ↦ W.pass (stop := .at y.2.1.pc mk 1) (.at_mark hwf hsy hm hzy) fun _ he ↦
    .inr ⟨_, hwk, (prep_eq (execDriver c.plan) c.threads hm _).mpr (walkThen_err he)⟩) G.pre.table.1 h2).bind fun st3 h3 ↦ ?_
  rcases h3 with h3 | h3
  · exact .done _ (.inr (.inr (.inr h3)))
  refine (w2_next G.placed G.pre G.layout h.cont h.contE hcl hwk rfl h3).bind fun st4 h4 ↦ ?_
  rcases h4 with h4 | h4
  · exact .done _ (.inr (.inr (.inl h4.1)))
  refine (iter1_curs G h.cont h.contE hcl h4).bind fun st5 h5 ↦ ?_
  rcases h5 with h5 | h5
  swap
  · exact .done _ (.inr (.inr (.inr (.inl h5))))
  refine (one_go G h5).bind fun st6 h6 ↦ ?_
  rcases h6 with h6 | h6 | h6
  · obtain ⟨y1, t1, mk1, _, _, _, _, _, _, _, hO, -, -, hF⟩ := id h6
    refine (two_walk G h6 (Stp := PassStop c s) fun y' t mk h1 hm h2 ↦ W.pass (stop := .at y'.2.1.pc mk 2)
      (by cases Walk.det hwk h1; exact .at_mark hwf (hsy.trans_eq (streams_reaches h2.reaches).symm) hm (hzy.reaches h2.reaches)) fun e he ↦ ?_).mono fun _ h ↦
      h.imp_right fun h ↦ .inr (.inr h)
    cases Walk.det hO.it1.walk1 h1
    obtain rfl : mk1 = mk := Option.some.inj (hO.it1.mark.symm.trans hm)
    cases Walk.det hO.it1.walk2 h2
    exact .inr ⟨_, h1, (prep_eq (execDriver c.plan) c.threads hm _).mpr
      (walkThen_ok h2 (kAt1_go (Nat.not_lt.mpr hF.small) (walkThen_err he)))⟩
  · exact .done _ (.inr (.inl h6.1))
  · exact .done _ (.inr (.inr (.inr (.inl h6))))

/-- **Any pass from the loop's head** (44) to the dispatch (1873), or to its end. `hsh`: the streams are short (`ShortBy.short`). -/
theorem pass_any (J : JoinLib c) (W : WalkFails c) (hz : SizesBy s) (hsh : Short c s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ Face1873 c s st' ∨ AtHead c s st' ∨ AtRet c st' ∨ PassStop c s st') st := by
  have G := J.lib
  obtain ⟨es', bl, σ, tb, h⟩ := h
  refine (head_any G W hz h).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  swap
  · exact .done _ (.inr h1)
  refine (two_any G J.reserve hsh h1).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨X, σ2, g2, rfl, h2⟩ | h2 | h2 | h2
  · refine (Pred.predict_step G.placed G.pre G.layout G.free J.push J.inv h2).bind fun st3 h3 ↦ ?_
    rcases h3 with ⟨p, own, σ3, h3⟩ | ⟨hq, σ3, h3⟩ | h3
    · refine (A2.checks_any G J.counts hz (Stp := PassStop c X.s) (fun k w _ h5 hr hin ↦ W.pass (stop := p.stop k) hin fun e he ↦
        .inr ⟨_, h3.walk, hr.err h5 he⟩) h3).mono fun st4 h4 ↦ ?_
      rcases h4 with h4 | ⟨h4 | h4, -⟩ | h4 | h4
      · exact .inl h4
      · exact .inr (.inr (.inl h4))
      · exact .inr (.inl h4)
      · exact .inr (.inr (.inr h4))
      · exact .inr (.inr (.inr (.inl h4)))
    · exact .done _ (.inr (.inl ⟨_, _, _, _, _, _, h2.model.walk, hq, h3⟩))
    · exact .done _ (.inr (.inr (.inr (.inl h3))))
  · exact .done _ (.inr (.inr (.inl h2.1)))
  · exact .done _ (.inr (.inl h2.1))
  · exact .done _ (.inr (.inr (.inr (.inl h2))))

/-- **A pass that the model does not dispatch** (`Turns.other`, to the epilogue), where the loop's head has `LoopBy` and `ShortBy`: back at the loop's head,
or at the epilogue, or at a stop. -/
theorem other_pass (J : JoinLib c) (W : WalkFails c) {Stop : MachineState → Prop} (hstop : ∀ st, PassStop c s st → Stop st) (hI : LoopBy s ∧ ShortBy s)
    (hd : ¬ Dispatches c s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtHead c s st' ∨ AtRet c st' ∨ Stop st') st := by
  refine (pass_any J W hI.left.sizes hI.right.short h).mono fun st' h' ↦ ?_
  rcases h' with ⟨t, yp, p, n, es', bl, own, σ, tb, h1, -⟩ | h' | h' | h'
  · obtain ⟨v, hP, -⟩ := h1.pass
    exact absurd ⟨t, p, n, v, hP.walk, hP.prep⟩ hd
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (hstop _ h'))

/-- **`Turns.other`** for the calls `G`: each with the callees' contracts (`JoinLib`), `walk::<Mem>`'s (`WalkFails`), and its passes' stops in `Stop`. -/
theorem turns_other {G : Ctx → Prop} {Stop : MachineState → Prop} (hJ : ∀ {c}, G c → JoinLib c) (hW : ∀ {c}, G c → WalkFails c)
    (hstop : ∀ {c s st}, G c → Cont c s → PassStop c s st → Stop st) {c : Ctx} {s : WalkState GPow} {st : MachineState} (hc : G c) (hI : LoopBy s ∧ ShortBy s)
    (hd : ¬ Dispatches c s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtHead c s st' ∨ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') st :=
  (other_pass (hJ hc) (hW hc) (fun _ ↦ hstop hc h.choose_spec.choose_spec.choose_spec.choose_spec.cont) hI hd h).mono fun _ h' ↦ h'.imp_right fun h' ↦ h'.imp_left fun h' ↦ ⟨c, hc, h'⟩

end

#guard_axioms head_any
#guard_axioms pass_any
#guard_axioms other_pass
#guard_axioms turns_other

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
