module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.ToTail
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Tail
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Ret

/-!
# `segments::run` (x86-64) from the outputs' last drop to its end

`DropsDone.run`: from 4690, where the outputs are dropped, the tail gives back the function's blocks and either starts the next pass
(`AgainAt`) or returns with the call's postcondition (`SegRunPost`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Dispatch segMachine)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPost)

public section

/-- **From the outputs' last drop**: the next pass at the dispatch's result, or `segments::run`'s return with its postcondition.
The pool's state at the drops' end is there at the next pass too. -/
theorem DropsDone.run [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}
    (hp : Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hcpy : MemcpySpec (c.S + WalkMem.walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + WalkMem.walkFrame)) (hdc : DispatchCounts c)
    (h : DropsDone c s t yp p n es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ w, Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w) ∧
        ∃ i es' bl' buf σ' tb', AgainAt c i w es' bl' buf σ' tb' st' ∧
          (PoolAt c σ tb (bl ++ own) st.data.dmem → PoolAt c σ' tb' (bl' ++ buf) st'.data.dmem)) ∨
      (st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧
        SegRunPost c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.m0 st'.data)) st := by
  refine (h.to_tail hp).bind fun _ ⟨hd, _, hT⟩ ↦ ?_
  have h1 := tail_run hp hL hpre hfree hcpy hdrop hdc hT
  rw [hd] at h1
  exact h1.bind fun _ h2 ↦ h2.elim (fun h2 ↦ .done _ (.inl h2)) fun ⟨_, _, _, _, hR, _⟩ ↦
    (ret_run hp hL hpre.toSegRunPre hR).mono fun _ h3 ↦ .inr h3

end

end ProverX64V3Clmul.Execute.SegRun.Top.Leave

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Leave.DropsDone.run
