module

public import ProverAsm.Model.Segments.LoopsDet
public import ProverX64V3Clmul.Execute.SegRun.Top.AtRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.FailRun
import ProverAsm.Heavy

/-!
# After a failed dispatch the result's words are those of `Ok(false)` (x86-64)

`AtRet` alone holds the result of some run of the model. The model has one result (`Loops.det`), and after a failed dispatch it is `ok none`
(`Failed.loops`), so the result's words are those of `Ok(false)` (`AtRet.okFalse`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Loops execDriver reach)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (failed_dispatch)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (body_of_ready)

public section

/-- **After a failed dispatch the model's run from the entry ends with `Ok(false)`.** -/
theorem Failed.loops [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} (h : Failed c p n yp)
    (hP : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)) : c.Run' c.x0 (.ok none) := by
  obtain ⟨v, hP, hy⟩ := hP
  refine hP.cont _ (Loops.abort hP.walk (body_of_ready hP.prep (d := none) ?_))
  rw [← hy]
  exact failed_dispatch h

/-- **The result's words at the epilogue are those of `Ok(false)`** where the model's run ends so: the `Ok` niche, then the byte `0`. -/
theorem AtRet.okFalse [Host] {c : Ctx} {st : MachineState} (h : AtRet c st) (hr : c.Run' c.x0 (.ok none)) :
    WordAt st.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.res + 8#64) 1 0 := by
  obtain ⟨_, _, _, _, hR, -⟩ := h
  obtain ⟨r, hr', hm⟩ := hR.run
  obtain rfl : r = .ok none := Loops.det hr' hr
  obtain ⟨-, -, h1, h2⟩ := hm
  exact ⟨h1, h2⟩

end

#guard_axioms Failed.loops
#guard_axioms AtRet.okFalse

end ProverX64V3Clmul.Execute.SegRun.Top
