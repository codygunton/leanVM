module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.CheckCut
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Other
import ProverAsm.Heavy

/-!
# A pass of `segments::run` with its calls of `walk::<Mem>`, in their order, before its dispatch (x86-64)

- `PassOver`: the pass is over with no dispatch, or in a stop;
- **`pass_walks`**: from the loop's head (44) for the model's state `s` to the first call of `walk::<Mem>` (to the first mark), then to the calls to iterations 1 to 5 (`LaterWalks`), then to the
  dispatch (1873). Each call is made from the state where the model's walk before it stops. So each of the six calls comes before the pass's launch;
- `LaterWalks.fin`: the same with a later state in the place of the dispatch.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState interpMark)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.WalkMem (WalkIn streams_reaches)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2 (Leaves LaterWalks)

/-- **The pass from `s` is over before a dispatch**: at the epilogue or at the loop's head (`Leaves`), or in a stop. -/
@[expose] public def PassOver [Host] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop := Leaves c s st ∨ PassStop c s st ∨ AllocAbort st

public section

variable [Host] {c : Ctx} {s x : WalkState GPow} {st w : MachineState} {Out Fin Fin' : MachineState → Prop} {pc mk r k : Nat}

theorem A2.LaterWalks.fin (h : LaterWalks c pc mk Out Fin r k x w) (hf : ∀ q, Fin q → Eventually (step1 Host.exe) (fun q ↦ Out q ∨ Fin' q) q) :
    LaterWalks c pc mk Out Fin' r k x w := by
  induction r generalizing k x w with
  | zero => exact Eventually.bind h fun q hq ↦ hq.elim (fun h ↦ .done _ (.inl h)) (hf q)
  | succ r ih => exact Eventually.mono h fun q hq ↦ hq.imp_right fun ⟨x', h1, h2, h3⟩ ↦ ⟨x', h1, h2, ih h3⟩

/-- **A pass from the loop's head with its calls of `walk::<Mem>`.** `hsh`: the streams are short (`ShortBy.short`). -/
theorem pass_walks (J : JoinLib c) (W : WalkFails c) (hz : SizesBy s) (hsh : Short c s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun v ↦ AtWalk c 56 s .first v ∧ Eventually (step1 Host.exe) (fun q ↦ PassOver c s q ∨ ∃ y mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧
      interpMark c.plan y.2.1.pc = some mk ∧ AtWalk c 98 y (.at y.2.1.pc mk 1) q ∧ LaterWalks c y.2.1.pc mk (PassOver c s) (Face1873 c s) 4 1 y q) v) st := by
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
  refine (two_cut G h6 (Stp := PassStop c s) fun y' t mk h1 hm h2 ↦ W.pass (stop := .at y'.2.1.pc mk 2)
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
      have h := A2.checks_cut G J.counts hz (Stp := PassStop c X.s) (fun k w _ h5 hr hin ↦ W.pass (stop := p.stop k) hin fun e he ↦ .inr ⟨_, h9.walk, hr.err h5 he⟩) h9
      rw [h9.pc, hms] at h
      exact h.mono fun _ ⟨a3, h3⟩ ↦ .inr ⟨X.u, hw2, a3, h3⟩
    · exact .done _ (.inl (.inl ⟨.inr ⟨_, _, _, _, _, _, h8.model.walk, hq, h9⟩, .of_exit h8.model.walk hq⟩))
    · exact .done _ (.inl (.inr (.inr h9)))
  · exact .done _ (.inl (.inl ⟨.inl ⟨h8.1, h8.2.last⟩, h8.2.ready⟩))
  · exact .done _ (.inl (.inl ⟨.inr h8.1, h8.2⟩))
  · exact .done _ (.inl (.inr (.inr h8)))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.pass_walks
