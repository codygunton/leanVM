module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.End
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Again
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ReadyFor

/-!
# `segments::run` (x86-64): from the end of a merged dispatch to the next pass

- `again_head`: from `continue 'loops` (1589, 4753) to the loop's head (44), with the pool's state;
- `drops_head`: from the outputs' last drop (4690) to the loop's head at the dispatch's result, or the call's return.

So a later pass starts as the first one does: at `Face44`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Dispatch segMachine)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPost)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre AgainAt DropsDone DispatchCounts)

public section

variable [Host] {c : Ctx} {s t w yp : WalkState GPow} {p : Prediction Arg} {n i : Nat} {es' : List ProverAsm.Model.Trace.Emit}
  {bl own buf : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **`continue 'loops` to the loop's head.** -/
theorem again_head (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame))
    (h : AgainAt c i w es' bl buf σ tb st) (hP : PoolAt c σ tb (bl ++ buf) st.data.dmem) : Eventually (step1 Host.exe) (Face44 c w) st :=
  (again hp hpre hL hfree h hP).mono fun _ ⟨σ', h⟩ ↦ ⟨es', bl, σ', tb, h⟩

/-- **From the outputs' last drop** (4690): the loop's head at the dispatch's result, or `segments::run`'s return with its postcondition. -/
theorem drops_head (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame))
    (hcpy : MemcpySpec (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)) (hdc : DispatchCounts c)
    (h : DropsDone c s t yp p n es' bl own σ tb st) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ w, Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w) ∧ Face44 c w st') ∨
      (st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧
        SegRunPost c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.m0 st'.data)) st := by
  refine (h.run hp hL hpre hfree hcpy hdrop hdc).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨w, hd, i, es2, bl2, buf, σ2, tb2, hA, hS⟩ | h1
  · exact (again_head hp hpre hL hfree hA (hS hP)).mono fun _ h ↦ .inl ⟨w, hd, h⟩
  · exact .done _ (.inr h1)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.drops_head
