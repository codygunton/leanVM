module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.W2

/-!
# `segments::run`'s serial part (x86-64): from the loop's head to iteration 2

`head_two`: a pass with a dispatch, from its head (44): the walk to the marked stream, the walk to iteration 1, iteration 1's cursors and `frame1`,
the walk to iteration 2 (its return at 373, `Two373`). The run stops at a failed allocation only.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (WalkIn streams_reaches)
open ProverAsm.Model.Segments (SizesBy prep Walk Prediction Arg execDriver execInterp)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {c : Ctx} {st : MachineState} {s y v : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}
  {bl : List Region} {σ : RtState} {tb : Option GPowHdr} {p : Prediction Arg} {n : Nat}

/-- **A pass with a dispatch, from the loop's head** (44) to the walk to iteration 2's return (373). -/
theorem head_two (G : Lib c) (hz : SizesBy s) (h : Head c s es' bl σ tb st) (hw : Walk (execInterp c.plan) .first s (.ok (true, y)))
    (hp : prep (execDriver (T := GPow) c.plan) c.threads y (.ready p n v)) :
    Eventually (step1 Host.exe) (fun st' ↦ Two373 c s es' st' ∨ AllocAbort st') st := by
  have hcl : s.1.Clean := (going_of_pre h.pre).go.counts.2
  have hwf := h.pre.planWF
  have hsy := (going_of_pre h.pre).go.streams.trans_eq (streams_reaches hw.reaches).symm
  have hzy := hz.reaches hw.reaches
  have hno : ¬ NoReady c s := fun hn ↦ hn y p n v hw hp
  refine (head_next G.placed G.pre G.layout (G.walk s .first (.first hz) (walk_ok hw)) G.pre.table.1 h).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨it, g, hit, h1⟩
  · exact .done _ (.inr h1)
  obtain rfl : it = itOf c := hit
  refine (w1_next G.placed G.layout h.cont h.contE hcl rfl h1).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨y2, bl2, σ2, tb2, h2⟩
  · exact absurd h2.2 hno
  have hwk := h2.walk
  cases ProverAsm.Model.Segments.Walk.det hw hwk
  refine (mark_next G.placed G.pre G.layout (fun mk hm ↦ by
    obtain ⟨t, -, ht, -⟩ := ready_walks hm hp
    exact G.walk y (.at y.2.1.pc mk 1) (.at_mark hwf hsy hm hzy) (walk_ok ht)) G.pre.table.1 h2).bind fun st3 h3 ↦ ?_
  rcases h3 with h3 | h3
  · exact .done _ (.inr h3)
  refine (w2_next G.placed G.pre G.layout h.cont h.contE hcl hwk rfl h3).bind fun st4 h4 ↦ ?_
  rcases h4 with h4 | h4
  · exact absurd h4.2 hno
  refine (iter1_curs G h.cont h.contE hcl h4).bind fun st5 h5 ↦ ?_
  rcases h5 with h5 | h5
  · refine (one_go G h5).bind fun st6 h6 ↦ ?_
    rcases h6 with h6 | h6 | h6
    · refine two_walk G h6 fun y' t mk h1 hm h2 ↦ ?_
      cases ProverAsm.Model.Segments.Walk.det hw h1
      obtain ⟨t', u, ht, -, hu⟩ := ready_walks hm hp
      cases ProverAsm.Model.Segments.Walk.det h2 ht
      exact G.walk t (.at y.2.1.pc mk 2) (.at_mark hwf (hsy.trans_eq (streams_reaches h2.reaches).symm) hm (hzy.reaches h2.reaches)) (walk_ok hu)
    · exact absurd h6.2 hno
    · exact .done _ (.inr h6)
  · exact .done _ (.inr h5)

end

#guard_axioms head_two

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
