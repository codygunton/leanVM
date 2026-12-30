module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Predict
public import ProverX64V3Clmul.Execute.WalkMem.WalkIn
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoPred
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadBounds
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PartCounts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Faces
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ShortBy
public import ProverX64V3Clmul.Runtime.FailStop

/-!
# `segments::run`'s serial part (x86-64): any pass

- **`pass_walks`**: any pass from the loop's head (44) to its first call of `walk::<Mem>`, then to the calls to iterations 1 to 5, each from the state where the model's walk before it stops,
  then to the dispatch (1873); or its end (`PassOver`). So the six calls of a pass come before its launch;
- `pass_any`: any pass from the loop's head to the dispatch (1873), or its end: the loop's head or the epilogue (4843), where the pass has no dispatch, or a stop;
- `pass_walks_pin`, `pass_any_pin`, `turns_serial_pin`: the same with `AtRetPin`, from `WalkFailsPin`: with `LanesPin.on`, after an error with the steps' `Vec` whole. `pass_walks` is the case without it;
- `pass_ready`: a pass that dispatches, to its dispatch;
- `turns_serial`: `Turns.serial`, `pass_any` for each call of a family.

The model's state at the loop's head has its sizes within its steps (`SizesBy`, a part of `LoopBy`) and short streams (`ShortBy`).

`WalkFails`: `walk::<Mem>`'s contract with an error in the model: the run may then end at an allocation-failure entry. A stop of the pass is a failed allocation, or an
allocation-failure entry where this pass of the model gives an error (`PassErr`, `PassStop`), which is the run's error (`PassErr.run`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState interpMark)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open ProverX64V3Clmul.Execute.WalkMem (WalkIn streams_reaches LanesPin)

@[expose] public section

/-- **`walk::<Mem>` to any stop that its state permits (`WalkIn`)**: it returns with its postcondition, or an allocation fails, or the model's walk gives an
error and the machine is at an allocation-failure entry (`FailStop`). -/
def WalkFails [Host] (c : Ctx) : Prop :=
  ∀ (x : WalkState GPow) stop, WalkIn stop x → WalkFrom c x stop (FailStop (∃ e, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .error e))

/-- **`WalkFails`, with `LanesPin.on` and after an error with the steps' `Vec` whole** (`WalkFromPin`), and a capacity overflow only where `W` holds. -/
def WalkFailsPin [Host] [LanesPin] (W : Prop) (c : Ctx) : Prop :=
  ∀ (x : WalkState GPow) stop, WalkIn stop x → WalkFromPin c x stop (FailStop ((∃ e, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .error e) ∧ W))

/-- **The model's pass from `s` gives the error `e`**: in the walk to the marked stream, or in the walks before a dispatch. -/
def PassErr [Kraken.Labels] (c : Ctx) (s : WalkState GPow) (e : ProverAsm.Model.Execute.ExecError) : Prop :=
  Walk (execInterp c.plan) .first s (.error e) ∨
    ∃ y, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ prep (execDriver (T := GPow) c.plan) c.threads y (.exit (.err e))

/-- **The stops of the pass from `s`**: a failed allocation, or an allocation-failure entry where the pass gives an error. -/
def PassStop [Host] (c : Ctx) (s : WalkState GPow) : MachineState → Prop := FailStop (∃ e, PassErr c s e)

/-- `PassStop` with a capacity overflow only where `W` holds. -/
def PassStopIf [Host] (W : Prop) (c : Ctx) (s : WalkState GPow) : MachineState → Prop := FailStop ((∃ e, PassErr c s e) ∧ W)

/-- **The pass from `s` is over before a dispatch**: at the epilogue or at the loop's head (`A2.Leaves`), or in a stop. -/
def PassOver [Host] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop := A2.Leaves c s st ∨ PassStop c s st ∨ AllocAbort st

/-- `PassOver` with `AtRetPin` and `PassStopIf`. -/
def PassOverPin [Host] [LanesPin] (W : Prop) (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop := A2.LeavesPin c s st ∨ PassStopIf W c s st ∨ AllocAbort st

end

public section

variable [Host] {c : Ctx} {st : MachineState} {s x : WalkState GPow}

/-- **The pass's error is the run's.** -/
theorem PassErr.run {e : ProverAsm.Model.Execute.ExecError} (h : PassErr c s e) (hc : Cont c s) : c.Run' c.x0 (.error e) := by
  rcases h with hw | ⟨_, hw, hp⟩
  · exact hc _ (Loops.fault hw)
  · exact hc _ (Loops.err hw (body_of_exit hp))

/-- Without `LanesPin.on` nothing more is asked. -/
theorem WalkFails.pin [LanesPin] (W : WalkFails c) (h : ¬ LanesPin.on) : WalkFailsPin True c :=
  fun x stop hin σ es bl tb m hm ↦ (W x stop hin σ es bl tb m hm).mono fun _ h' ↦ h'.imp (fun h' ↦ ⟨h'.1, h'.2.1, h'.2.2, fun o ↦ (h o).elim⟩) (·.imp fun h ↦ ⟨h, trivial⟩)

/-- Without `LanesPin.on` nothing more is said. -/
theorem passOverPin_off [LanesPin] (h : ¬ LanesPin.on) : PassOverPin True c s = PassOver c s := by
  have e : AtRetPin c = AtRet c := funext fun _ ↦ propext ⟨And.left, fun h' ↦ ⟨h', fun o ↦ (h o).elim⟩⟩
  funext st
  unfold PassOverPin PassOver A2.LeavesPin A2.Leaves PassStopIf PassStop
  rw [e, and_true]

/-- **A walk whose error is the pass's** stops at a stop of the pass. -/
theorem WalkFailsPin.pass [LanesPin] {N : Prop} (W : WalkFailsPin N c) {stop : ProverAsm.Model.Segments.Stop} (hin : WalkIn (toExecStop stop) x)
    (h : ∀ e, Walk (execInterp c.plan) stop x (.error e) → PassErr c s e) : WalkFromPin c x (toExecStop stop) (PassStopIf N c s) :=
  fun σ es bl tb m hm ↦ (W x _ hin σ es bl tb m hm).mono fun _ h' ↦ h'.imp_right fun h' ↦ h'.imp (And.imp_left fun ⟨e, he⟩ ↦ ⟨e, h e (walk_error he)⟩)

/-- The walks up to a later state in the place of `Fin`. -/
theorem A2.LaterWalks.fin {w : MachineState} {Out Fin Fin' : MachineState → Prop} {pc mk r k : Nat} (h : A2.LaterWalks c pc mk Out Fin r k x w) (hf : ∀ q, Fin q → Eventually (step1 Host.exe) (fun q ↦ Out q ∨ Fin' q) q) :
    A2.LaterWalks c pc mk Out Fin' r k x w := by
  induction r generalizing k x w with
  | zero => exact Eventually.bind h fun q hq ↦ hq.elim (fun h ↦ .done _ (.inl h)) (hf q)
  | succ r ih => exact Eventually.mono h fun q hq ↦ hq.imp_right fun ⟨x', h1, h2, h3⟩ ↦ ⟨x', h1, h2, ih h3⟩

/-- **A pass from the loop's head with its calls of `walk::<Mem>`**, with `AtRetPin`. `hsh`: the streams are short (`ShortBy.short`). -/
theorem pass_walks_pin [LanesPin] {N : Prop} (J : JoinLib c) (W : WalkFailsPin N c) (hz : SizesBy s) (hsh : Short c s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun v ↦ AtWalk c 56 s .first v ∧ Eventually (step1 Host.exe) (fun q ↦ PassOverPin N c s q ∨ ∃ y mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧
      interpMark c.plan y.2.1.pc = some mk ∧ AtWalk c 98 y (.at y.2.1.pc mk 1) q ∧ A2.LaterWalks c y.2.1.pc mk (PassOverPin N c s) (Face1873 c s) 4 1 y q) v) st := by
  have G := J.lib
  obtain ⟨es', bl, σ, tb, h⟩ := h
  have hcl : s.1.Clean := (going_of_pre h.pre).go.counts.2
  refine (head_cut G.placed G.pre G.layout (W.pass (stop := .first) (.first hz) fun _ he ↦ .inl he) G.pre.table.1 h).mono fun v ⟨a, hv⟩ ↦ ⟨a, hv.bind fun st1 h1 ↦ ?_⟩
  rcases h1 with h1 | ⟨it, g, hit, h1⟩
  · exact .done _ (.inl (.inr (.inl h1)))
  obtain rfl : it = itOf c := hit
  refine (w1_next G.placed G.layout h.cont h.contE hcl rfl h1).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨y, bl2, σ2, tb2, h2⟩
  · exact .done _ (.inl (.inl ⟨.inl ⟨h2.1, h2.2.last⟩, h2.2.ready⟩))
  have hwk := h2.walk
  have hwf := h.pre.planWF
  have hsy := (going_of_pre h.pre).go.streams.trans_eq (streams_reaches hwk.reaches).symm
  have hzy := hz.reaches hwk.reaches
  refine (mark_cut G.placed G.pre G.layout (fun mk hm ↦ W.pass (stop := .at y.2.1.pc mk 1) (.at_mark hwf hsy hm hzy) fun _ he ↦
    .inr ⟨_, hwk, (prep_eq (execDriver c.plan) c.threads hm _).mpr (walkThen_err he)⟩) G.pre.table.1 h2).mono fun v1 ⟨mk, hmk, a1, hv1⟩ ↦
      .inr ⟨y, mk, hwk, hmk, a1, Eventually.bind hv1 fun st3 h3 ↦ ?_⟩
  -- from the return of the walk to iteration 1
  rcases h3 with h3 | h3
  · exact .done _ (.inl (.inr (.inl h3)))
  refine (w2_next G.placed G.pre G.layout h.cont h.contE hcl hwk rfl h3).bind fun st4 h4 ↦ ?_
  rcases h4 with h4 | h4
  · exact .done _ (.inl (.inl ⟨.inl ⟨h4.1, h4.2.last⟩, h4.2.ready⟩))
  refine (iter1_curs G h.cont h.contE hcl h4).bind fun st5 h5 ↦ ?_
  rcases h5 with h5 | h5
  swap
  · exact .done _ (.inl (.inr (.inr h5)))
  refine (one_go G h5).bind fun st6 h6 ↦ ?_
  rcases h6 with h6 | h6 | h6
  rotate_left
  · exact .done _ (.inl (.inl ⟨.inr h6.1, h6.2⟩))
  · exact .done _ (.inl (.inr (.inr h6)))
  obtain ⟨y1, t1, mk1, _, _, _, _, _, _, _, hO, -, -, hF⟩ := id h6
  refine (two_cut G h6 (Stp := PassStopIf N c s) fun y' t mk h1 hm h2 ↦ W.pass (stop := .at y'.2.1.pc mk 2)
    (by cases Walk.det hwk h1; exact .at_mark hwf (hsy.trans_eq (streams_reaches h2.reaches).symm) hm (hzy.reaches h2.reaches)) fun e he ↦ ?_).mono fun v2 ⟨y2, t, mk2, b1, b2, b3, a2, hv2⟩ ↦ ?_
  · cases Walk.det hO.it1.walk1 h1
    obtain rfl : mk1 = mk := Option.some.inj (hO.it1.mark.symm.trans hm)
    cases Walk.det hO.it1.walk2 h2
    exact .inr ⟨_, h1, (prep_eq (execDriver c.plan) c.threads hm _).mpr
      (walkThen_ok h2 (kAt1_go (Nat.not_lt.mpr hF.small) (walkThen_err he)))⟩
  cases Walk.det hwk b1
  obtain rfl : mk = mk2 := Option.some.inj (hmk.symm.trans b2)
  refine .inr ⟨t, b3, a2, Eventually.bind hv2 fun st7 h7 ↦ ?_⟩
  -- from the return of the walk to iteration 2
  rcases h7 with h7 | h7
  swap
  · exact .done _ (.inl (.inr (.inl h7)))
  refine (two_any_walked G J.reserve hsh h7).bind fun st8 h8 ↦ ?_
  rcases h8 with ⟨X, σ2, g2, rfl, hw1, hw2, h8⟩ | h8 | h8 | h8
  · refine (Pred.predict_step G.placed G.pre G.layout G.free J.push J.inv h8).bind fun st9 h9 ↦ ?_
    rcases h9 with ⟨p, own, σ3, h9⟩ | ⟨hq, σ3, h9⟩ | h9
    · have e1 := h9.walk
      cases Walk.det hwk e1
      obtain rfl : mk = X.ms := Option.some.inj (hmk.symm.trans h8.model.mark)
      cases Walk.det b3 hw1
      have hms : p.stream = X.ms := by
        have h := h9.mark
        rw [h9.pc] at h
        exact Option.some.inj (h.symm.trans hmk)
      have h := A2.checks_cut G J.counts hz (Stp := PassStopIf N c X.s) (fun k w _ h5 hr hin ↦ W.pass (stop := p.stop k) hin fun e he ↦ .inr ⟨_, h9.walk, hr.err h5 he⟩) h9
      rw [h9.pc, hms] at h
      exact h.mono fun _ ⟨a3, h3⟩ ↦ .inr ⟨X.u, hw2, a3, h3⟩
    · exact .done _ (.inl (.inl ⟨.inr ⟨_, _, _, _, _, _, h8.model.walk, hq, h9⟩, .of_exit h8.model.walk hq⟩))
    · exact .done _ (.inl (.inr (.inr h9)))
  · exact .done _ (.inl (.inl ⟨.inl ⟨h8.1, h8.2.last⟩, h8.2.ready⟩))
  · exact .done _ (.inl (.inl ⟨.inr h8.1, h8.2⟩))
  · exact .done _ (.inl (.inr (.inr h8)))

/-- **A pass from the loop's head with its calls of `walk::<Mem>`.** `hsh`: the streams are short (`ShortBy.short`). -/
theorem pass_walks (J : JoinLib c) (W : WalkFails c) (hz : SizesBy s) (hsh : Short c s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun v ↦ AtWalk c 56 s .first v ∧ Eventually (step1 Host.exe) (fun q ↦ PassOver c s q ∨ ∃ y mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧
      interpMark c.plan y.2.1.pc = some mk ∧ AtWalk c 98 y (.at y.2.1.pc mk 1) q ∧ A2.LaterWalks c y.2.1.pc mk (PassOver c s) (Face1873 c s) 4 1 y q) v) st := by
  let _ : LanesPin := ⟨False⟩
  have h' := pass_walks_pin J (W.pin id) hz hsh h
  rwa [passOverPin_off id] at h'

/-- **Any pass from the loop's head** (44) to the dispatch (1873), or to its end. `hsh`: the streams are short (`ShortBy.short`). -/
theorem pass_any (J : JoinLib c) (W : WalkFails c) (hz : SizesBy s) (hsh : Short c s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ Face1873 c s st' ∨ A2.Leaves c s st' ∨ PassStop c s st') st :=
  (pass_walks J W hz hsh h).bind fun _ h ↦ h.2.bind fun _ h ↦ Or.elim h (fun h ↦ .done _ (.inr (h.imp_right fun h ↦ h.elim id .inl))) fun ⟨_, _, _, _, _, h⟩ ↦
    h.all.mono fun _ h ↦ h.symm.imp_right fun h ↦ h.imp_right fun h ↦ h.elim id .inl

/-- **Any pass from the loop's head** (44) to the dispatch (1873), or to its end, with `AtRetPin`. `hsh`: the streams are short (`ShortBy.short`). -/
theorem pass_any_pin [LanesPin] {N : Prop} (J : JoinLib c) (W : WalkFailsPin N c) (hz : SizesBy s) (hsh : Short c s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ Face1873 c s st' ∨ A2.LeavesPin c s st' ∨ PassStopIf N c s st') st :=
  (pass_walks_pin J W hz hsh h).bind fun _ h ↦ h.2.bind fun _ h ↦ Or.elim h (fun h ↦ .done _ (.inr (h.imp_right fun h ↦ h.elim id .inl))) fun ⟨_, _, _, _, _, h⟩ ↦
    h.all.mono fun _ h ↦ h.symm.imp_right fun h ↦ h.imp_right fun h ↦ h.elim id .inl

/-- **A pass that dispatches**, from the loop's head (44) to the dispatch (1873), or to a failed allocation. `hw`, `hp`: the model's pass has its dispatch of `p`; then the
other ends of a pass (`A2.Leaves`) and an error do not occur, and the machine's prediction is the model's. -/
theorem pass_ready {t v : WalkState GPow} {p : Prediction Arg} {n : Nat} (J : JoinLib c) (W : WalkFails c) (hz : SizesBy s)
    (hw : Walk (execInterp c.plan) .first s (.ok (true, t))) (hp : prep (execDriver (T := GPow) c.plan) c.threads t (.ready p n v)) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ es' bl own σ tb,
      Ready c s t ((execDriver c.plan).prepare v (reach p n)) p n es' bl own σ tb st' ∧ PoolAt c σ tb (bl ++ own) st'.data.dmem) st := by
  refine (pass_any J W hz (short_of_ready hw hp) h).mono fun st1 h1 ↦ ?_
  rcases h1 with ⟨t', yp, p', n', es', bl, own, σ, tb, hR, hP⟩ | ⟨-, hn⟩ | h1 | ⟨⟨e, he⟩, -⟩
  · obtain ⟨v', hv, rfl⟩ := id hR.pass
    cases Walk.det hw hv.walk
    cases prep_det hp hv.prep
    exact .inr ⟨es', bl, own, σ, tb, hR, hP⟩
  · exact absurd hp (hn _ _ _ _ hw)
  · exact .inl h1
  · rcases he with he | ⟨y, hy, he⟩
    · cases Walk.det hw he
    · cases Walk.det hw hy
      cases prep_det hp he

/-- **`Turns.serial`**, for the calls `G` and an invariant `I` with the bounds of the loop's head: each call with the callees' contracts (`JoinLib`) and
`walk::<Mem>`'s (`WalkFails`), and its passes' stops in `Stop`. -/
theorem turns_serial {G : Ctx → Prop} {I : WalkState GPow → Prop} {Stop : MachineState → Prop} (hJ : ∀ {c}, G c → JoinLib c) (hW : ∀ {c}, G c → WalkFails c)
    (hI : ∀ {s}, I s → SizesBy s ∧ ShortBy s) (hstop : ∀ {c s st}, G c → Cont c s → PassStop c s st → Stop st) {c : Ctx} {s : WalkState GPow} {st : MachineState}
    (hc : G c) (hs : I s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ Face1873 c s st' ∨ AtHead c s st' ∨ (AtRet c st' ∧ LastPass c s) ∨ Stop st') st :=
  (pass_any (hJ hc) (hW hc) (hI hs).left (hI hs).right.short h).mono fun _ h' ↦ by
    rcases h' with h' | ⟨h' | h', -⟩ | h'
    · exact .inl h'
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inl h')
    · exact .inr (.inr (.inr (hstop hc h.choose_spec.choose_spec.choose_spec.choose_spec.cont h')))

/-- **`turns_serial` with `AtRetPin`**, for the calls `G` and an invariant `I` with the bounds of the loop's head: each call with the callees' contracts (`JoinLib`) and
`walk::<Mem>`'s (`WalkFailsPin`), and its passes' stops in `Stop`. -/
theorem turns_serial_pin [LanesPin] {N : Prop} {G : Ctx → Prop} {I : WalkState GPow → Prop} {Stop : MachineState → Prop} (hJ : ∀ {c}, G c → JoinLib c) (hW : ∀ {c}, G c → WalkFailsPin N c)
    (hI : ∀ {s}, I s → SizesBy s ∧ ShortBy s) (hstop : ∀ {c s st}, G c → Cont c s → PassStopIf N c s st → Stop st) {c : Ctx} {s : WalkState GPow} {st : MachineState}
    (hc : G c) (hs : I s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ Face1873 c s st' ∨ AtHead c s st' ∨ (AtRetPin c st' ∧ LastPass c s) ∨ Stop st') st :=
  (pass_any_pin (hJ hc) (hW hc) (hI hs).left (hI hs).right.short h).mono fun _ h' ↦ by
    rcases h' with h' | ⟨h' | h', -⟩ | h'
    · exact .inl h'
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inl h')
    · exact .inr (.inr (.inr (hstop hc h.choose_spec.choose_spec.choose_spec.choose_spec.cont h')))

end

#guard_axioms pass_walks_pin
#guard_axioms pass_walks
#guard_axioms pass_any
#guard_axioms pass_any_pin
#guard_axioms pass_ready
#guard_axioms turns_serial
#guard_axioms turns_serial_pin

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
