module

public import ProverAsm.Model.Segments.PassSteps
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.FromEntry
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Later
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.OneGo

/-!
# `segments::run` (x86-64): all the passes of its loop

From the loop's head (44) at the model's `s`, a pass is one of two:

- the model's pass dispatches (`Dispatches`): the serial part (`Parts`, `serial_ready`), the dispatch to the outputs' last drop (4690, `Dispatched`), then
  `drops_head`;
- it does not (`Turns.other`): the walks or the tests end it at the return or at the head.

Each pass that comes back to the head has made a step (`pass_steps`), so `passes` ends at the return with `SegRunPost`, or at a stop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Walk prep reach body execDriver execInterp segMachine Dispatch pass_steps)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPost)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DropsDone DispatchCounts)

@[expose] public section

/-- **`segments::run` returned** with its postcondition. -/
def Returned [Host] (c : Ctx) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    SegRunPost c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.m0 st.data

/-- **4690**: the dispatch of `p` from `yp` merged, its outputs dropped, with the pool's state. -/
def Dispatched [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr),
    DropsDone c s t yp p n es' bl own σ tb st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem

/-- **What each pass that goes on keeps of the model's state at the loop's head** (`LoopBy`). -/
def PassKeeps [Kraken.Labels] (c : Ctx) (I : WalkState GPow → Prop) : Prop :=
  ∀ {s y w : WalkState GPow}, Walk (execInterp c.plan) .first s (.ok (true, y)) →
    body (execDriver c.plan) (segMachine c.plan) c.threads y (.cont w) → I s → I w

/-- **What a pass does after the serial part**, up to the stops `Stop`, where the loop's head has `I`. `launch`: from `Ready` through the workers, the merge and the drops, or to the
return (a failed dispatch). `other`: a pass that the model does not dispatch. -/
structure Turns [Host] (c : Ctx) (I : WalkState GPow → Prop) (Stop : MachineState → Prop) : Prop where
  launch : ∀ {s t v p n st}, I s → ReadyFor c s t v p n st → Eventually (step1 Host.exe)
    (fun st' ↦ (∃ t yp p n, Dispatched c s t yp p n st') ∨ Returned c st' ∨ Stop st') st
  other : ∀ {s st}, ¬ Dispatches c s → Face44 c s st → Eventually (step1 Host.exe)
    (fun st' ↦ AtHead c s st' ∨ Returned c st' ∨ Stop st') st

end

public section

variable [Host] {c : Ctx} {I : WalkState GPow → Prop} {Stop : MachineState → Prop} {s : WalkState GPow} {st : MachineState}

/-- **One pass**: back at the head with more steps, or the return, or a stop. -/
theorem pass (P : Parts c) (R : Turns c I Stop) (hI : PassKeeps c I) (hstop : ∀ st, AllocAbort st → Stop st) (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hdc : DispatchCounts c) (hs : I s) (h : Face44 c s st) : Eventually (step1 Host.exe) (fun st' ↦
      (∃ w, (s.2.1.steps < w.2.1.steps ∧ s.2.1.steps < maxSteps) ∧ I w ∧ Face44 c w st') ∨ Returned c st' ∨ Stop st') st := by
  by_cases hd : Dispatches c s
  · obtain ⟨y, p, n, v, hw, hq⟩ := hd
    refine Eventually.bind (serial_ready P hw hq h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    swap
    · exact .done _ (.inr (.inr (hstop _ h1)))
    refine (R.launch hs h1).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨t, yp, p, n, es', bl, own, σ, tb, hD, hP⟩ | h2
    swap
    · exact .done _ (.inr h2)
    obtain ⟨v, hpass, rfl⟩ := hD.pass
    refine (drops_head hp hpre hL hfree hcpy hdrop hdc hD hP).mono fun st3 h3 ↦ ?_
    rcases h3 with ⟨w, hdw, h3⟩ | h3
    · have hb : body (execDriver c.plan) (segMachine c.plan) c.threads t (.cont w) := ⟨_, hpass.prep, _, hdw, rfl⟩
      exact .inl ⟨w, pass_steps hpass.walk hb, hI hpass.walk hb hs, h3⟩
    · exact .inr (.inl h3)
  · refine (R.other hd h).mono fun st1 h1 ↦ h1.imp_left ?_
    rintro ⟨y, w, es', bl, σ, tb, hw, hq, h1⟩
    exact ⟨w, pass_steps hw ⟨_, hq, rfl⟩, hI hw ⟨_, hq, rfl⟩ hs, es', bl, σ, tb, h1⟩

/-- **All the passes**, from the loop's head to the return with `SegRunPost`, or to a stop. -/
theorem passes (P : Parts c) (R : Turns c I Stop) (hI : PassKeeps c I) (hstop : ∀ st, AllocAbort st → Stop st) (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hdc : DispatchCounts c) (s : WalkState GPow) (st : MachineState) (hs : I s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ Returned c st' ∨ Stop st') st := by
  refine (pass P R hI hstop hp hpre hL hfree hcpy hdrop hdc hs h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨w, hlt, hw, h1⟩ | h1
  · exact passes P R hI hstop hp hpre hL hfree hcpy hdrop hdc w st1 hw h1
  · exact .done _ h1
termination_by maxSteps - s.2.1.steps
decreasing_by omega

/-- **`segments::run`**, from its entry to its return with `SegRunPost`, or to a stop. -/
theorem segRun_passes {S0 off : Nat} {tbk cell : BitVec 64} (P : Parts c) (R : Turns c I Stop) (hI : PassKeeps c I) (hstop : ∀ st, AllocAbort st → Stop st)
    (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)) (hdc : DispatchCounts c) (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S)
    (htb : tbk = c.σ0.tls 0) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (h0 : I c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ Returned c st' ∨ Stop st') ⟨c.m0, Host.addrOf c.k⟩ :=
  (segRun_head hp hpre hL hc hS htb hpool).bind fun st1 ⟨σ, h, _⟩ ↦
    passes P R hI hstop hp hpre hL hfree hcpy hdrop hdc c.x0 st1 h0 ⟨[], c.bl0, σ, c.tb0, h⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.segRun_passes
