module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.ToTail
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Tail

/-!
# `segments::run` (x86-64) from the outputs' last drop to its end

`DropsDone.run`: from 4690, where the outputs are dropped, the tail gives back the function's blocks and either starts the next pass
(`AgainAt`) or goes to the epilogue (`AtRet`, 4843). `ret_run` goes on to the caller.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Dispatch segMachine)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

public section

/-- **From the outputs' last drop**: the next pass at the dispatch's result, or the epilogue. The pool's state is there too. -/
theorem DropsDone.run [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}
    (hp : Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hcpy : MemcpySpec (c.S + WalkMem.walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + WalkMem.walkFrame)) (hdc : DispatchCounts c)
    (h : DropsDone c s t yp p n es' bl own σ tb st) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ w, Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w) ∧
        ∃ i es' bl' buf σ' tb', AgainAt c i w es' bl' buf σ' tb' st' ∧ PoolAt c σ' tb' (bl' ++ buf) st'.data.dmem) ∨
      AtRet c st') st := by
  refine (h.to_tail hp).bind fun _ ⟨hd, _, hT⟩ ↦ (tail_run hp hL hpre hfree hcpy hdrop hdc hT).mono fun _ h2 ↦ ?_
  rw [← hd] at hP
  rcases h2 with ⟨w, hw, i, es', bl', buf, σ', tb', hA, hS⟩ | ⟨_, _, _, _, hR, hS⟩
  · exact .inl ⟨w, hw, i, es', bl', buf, σ', tb', hA, hS hP⟩
  · exact .inr ⟨_, _, _, _, hR, hS hP⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Leave

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Leave.DropsDone.run
