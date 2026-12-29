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
- it does not (`Turns.other`): the walks or the tests end it at the epilogue or at the head.

Each pass that comes back to the head has made a step (`pass_steps`), so `passes` ends at the epilogue (`AtRet`), or at a stop.

The call is one of a family `G` (`Turns`): a dispatch that sets the pool up goes on as the rebased call (`Ctx.rebase`), and is at the epilogue as that call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SizesBy Prediction Arg Walk prep reach body execDriver execInterp segMachine Dispatch pass_steps)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre StartPre DropsDone DispatchCounts)

@[expose] public section

/-- **4690**: the dispatch of `p` from `yp` merged, its outputs dropped, with the pool's state. -/
def Dispatched [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr),
    DropsDone c s t yp p n es' bl own σ tb st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem

/-- **What each pass that goes on keeps of the model's state at the loop's head** (`LoopBy`). -/
def PassKeeps [Kraken.Labels] (c : Ctx) (I : WalkState GPow → Prop) : Prop :=
  ∀ {s y w : WalkState GPow}, Walk (execInterp c.plan) .first s (.ok (true, y)) →
    body (execDriver c.plan) (segMachine c.plan) c.threads y (.cont w) → I s → I w

/-- **What the passes take of a call `c`**, at each pass: the serial part's four parts, the placed code, the entry's facts, and the C library's and
the drops' contracts below the frame. -/
structure PassLib [Host] (c : Ctx) : Prop where
  parts : Parts c
  placed : Placed code c.k
  pre : EntryPre c
  layout : Layout c
  free : FreeSpec c.rt (c.S + walkFrame)
  cpy : MemcpySpec (c.S + walkFrame)
  drop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)
  counts : DispatchCounts c

/-- **What a pass does after the serial part**, up to the stops `Stop`, where the loop's head has `I`. The call that runs is one of `G`: a pass that
sets the pool up goes on as another call (`Ctx.rebase`), with the pool's blocks live. `launch`: from `Ready` through the workers, the merge and the
drops, or to the return (a failed dispatch). `other`: a pass that the model does not dispatch. -/
structure Turns [Host] (G : Ctx → Prop) (I : WalkState GPow → Prop) (Stop : MachineState → Prop) : Prop where
  launch : ∀ {c s t v p n st}, G c → I s → ReadyFor c s t v p n st → Eventually (step1 Host.exe)
    (fun st' ↦ (∃ c' t yp p n, G c' ∧ Dispatched c' s t yp p n st') ∨ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') st
  other : ∀ {c s st}, G c → I s → ¬ Dispatches c s → Face44 c s st → Eventually (step1 Host.exe)
    (fun st' ↦ AtHead c s st' ∨ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') st

end

public section

variable [Host] {G : Ctx → Prop} {c : Ctx} {I : WalkState GPow → Prop} {Stop : MachineState → Prop} {s : WalkState GPow} {st : MachineState}

/-- **One pass**: back at the head with more steps, or the epilogue, or a stop. The call may be another one of `G` then. `hIz`: the walks
take the lists' bounds. -/
theorem pass (hG : ∀ {c}, G c → PassLib c) (R : Turns G I Stop) (hI : ∀ {c}, G c → PassKeeps c I) (hIz : ∀ s, I s → SizesBy s)
    (hstop : ∀ st, AllocAbort st → Stop st) (hc : G c)
    (hs : I s) (h : Face44 c s st) : Eventually (step1 Host.exe) (fun st' ↦
      (∃ c' w, G c' ∧ (s.2.1.steps < w.2.1.steps ∧ s.2.1.steps < maxSteps) ∧ I w ∧ Face44 c' w st') ∨ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') st := by
  by_cases hd : Dispatches c s
  · obtain ⟨y, p, n, v, hw, hq⟩ := hd
    refine Eventually.bind (serial_ready (hG hc).parts (hIz _ hs) hw hq h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    swap
    · exact .done _ (.inr (.inr (hstop _ h1)))
    refine (R.launch hc hs h1).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨c', t, yp, p, n, hc', es', bl, own, σ, tb, hD, hP⟩ | h2
    swap
    · exact .done _ (.inr h2)
    have L := hG hc'
    obtain ⟨v, hpass, rfl⟩ := hD.pass
    refine (drops_head L.placed L.pre L.layout L.free L.cpy L.drop L.counts hD hP).mono fun st3 h3 ↦ ?_
    rcases h3 with ⟨w, hdw, h3⟩ | h3
    · have hb : body (execDriver c'.plan) (segMachine c'.plan) c'.threads t (.cont w) := ⟨_, hpass.prep, _, hdw, rfl⟩
      exact .inl ⟨c', w, hc', pass_steps hpass.walk hb, hI hc' hpass.walk hb hs, h3⟩
    · exact .inr (.inl ⟨c', hc', h3⟩)
  · refine (R.other hc hs hd h).mono fun st1 h1 ↦ h1.imp_left ?_
    rintro ⟨y, w, es', bl, σ, tb, hw, hq, h1⟩
    exact ⟨c, w, hc, pass_steps hw ⟨_, hq, rfl⟩, hI hc hw ⟨_, hq, rfl⟩ hs, es', bl, σ, tb, h1⟩

/-- **All the passes**, from the loop's head to the epilogue of a call of `G`, or to a stop. -/
theorem passes (hG : ∀ {c}, G c → PassLib c) (R : Turns G I Stop) (hI : ∀ {c}, G c → PassKeeps c I) (hIz : ∀ s, I s → SizesBy s)
    (hstop : ∀ st, AllocAbort st → Stop st) (c : Ctx) (s : WalkState GPow) (st : MachineState) (hc : G c) (hs : I s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') st := by
  refine (pass hG R hI hIz hstop hc hs h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨c', w, hc', hlt, hw, h1⟩ | h1
  · exact passes hG R hI hIz hstop c' w st1 hc' hw h1
  · exact .done _ h1
termination_by maxSteps - s.2.1.steps
decreasing_by omega

/-- **`segments::run`**, from its entry as the call `c` to its epilogue as a call of `G`, or to a stop. -/
theorem segRun_passes {S0 off : Nat} {tbk cell : BitVec 64} (hG : ∀ {c}, G c → PassLib c) (R : Turns G I Stop) (hI : ∀ {c}, G c → PassKeeps c I)
    (hIz : ∀ s, I s → SizesBy s) (hstop : ∀ st, AllocAbort st → Stop st) (hcG : G c) (hpre : StartPre c) (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S)
    (htb : tbk = c.σ0.tls 0) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (h0 : I c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') ⟨c.m0, Host.addrOf c.k⟩ :=
  (segRun_head (hG hcG).placed hpre (hG hcG).layout hc hS htb hpool).bind fun st1 ⟨σ, h, _⟩ ↦
    passes hG R hI hIz hstop c c.x0 st1 hcG h0 ⟨[], c.bl0, σ, c.tb0, h⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.segRun_passes
