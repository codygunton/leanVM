module

public import ProverAsm.Contract.Prove.SegSerial
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverAsm.Heavy

/-!
# What the run's input gives a call of `segments::run` (x86-64)

`RunFits plan x0`: the model's run from `x0` gives no error. `runFits_start`: so it is on an input that has a serial observation of the run.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open LeanVM.Prover
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Contract.Prove (SerialRun run_no_error)
open ProverAsm.Model.Execute (Plan WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Loops execDriver segMachine)
open ProverX64V3Clmul.Execute.ExecOnce (seedState seedState_start)

/-- **The run of the plan from `x0` gives no error.** Then the machine's code comes to no panic. -/
public structure RunFits (plan : Plan) (x0 : WalkState GPow) : Prop where
  noErr : ∀ T err, ¬ Loops (execDriver plan) (segMachine plan) T x0 (.error err)

public section

/-- **At the start of the published run.** -/
theorem runFits_start {x : Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
    {es : List ProverAsm.Model.Trace.Emit} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es) :
    RunFits (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) where
  noErr _ _ h := by
    rw [seedState_start hser.start] at h
    exact run_no_error hv hsp hser h

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.runFits_start
