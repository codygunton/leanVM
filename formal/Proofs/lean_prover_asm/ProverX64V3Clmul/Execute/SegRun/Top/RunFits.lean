module

public import ProverAsm.Contract.Prove.SegSerial
public import ProverAsm.Model.Segments.SegRoom
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverAsm.Heavy

/-!
# What the run's input gives a call of `segments::run` (x86-64)

`RunFits plan x0`: the model's run from `x0` gives no error, and each segment's walk has room for its lists. `runFits_start`: so it is on an input that has a serial observation of the
run and whose hints satisfy `eventsFit`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open LeanVM.Prover
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Contract.Prove (SerialRun run_no_error)
open ProverAsm.Model.Execute (Plan WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Loops execDriver segMachine segInit Prediction Arg WalkRoom eventsFit)
open ProverX64V3Clmul.Execute.ExecOnce (seedState seedState_start)

/-- **The run of the plan from `x0` stays within what the machine's code can do** without an error and without a capacity overflow. -/
public structure RunFits (plan : Plan) (x0 : WalkState GPow) : Prop where
  /-- The model's run gives no error. -/
  noErr : ∀ T err, ¬ Loops (execDriver plan) (segMachine plan) T x0 (.error err)
  /-- Each segment's walk has room for its events, counts, links and lanes. -/
  room : ∀ (x : WalkState GPow) (p : Prediction Arg) (bs : List Nat) (i : Nat), WalkRoom plan (segInit x p bs i)

public section

/-- **At the start of the published run.** `hf`: the hints look at few cells; no premise of the statement gives it. -/
theorem runFits_start {x : Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
    {es : List ProverAsm.Model.Trace.Emit} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es)
    (hf : eventsFit x.adv = true) :
    RunFits (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) where
  noErr _ _ h := by
    rw [seedState_start hser.start] at h
    exact run_no_error hv hsp hser h
  room := by
    obtain ⟨hgood, henc, hw, -, hctx, -⟩ := hsp.context hv
    obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
    obtain ⟨hP, -⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc (by rw [hw]; exact hv.2.2.2.2) hC
    refine ProverAsm.Model.Segments.walkRoom_init hP (hctx.symm.trans hC) hv.2.2.2.1 hf ?_
    show 0 < (program.decoded.compiled program.decoded.hints).prog.size
    rw [henc.size]
    exact Nat.two_pow_pos _

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.runFits_start
