module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverAsm.Model.Segments.PassSteps
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.EntryHead
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Later
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.OneGo
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Faces

/-!
# `segments::run` (x86-64): all the passes of its loop

From the loop's head (44) at the model's `s`, the serial part of a pass (`Turns.serial`) comes to the dispatch (1873), or the pass ends there: at the loop's
head, at the epilogue or at a stop. From the dispatch (`Turns.launch`) the pass comes to the outputs' last drop (4690, `Dispatched`), then `drops_head`.

Each pass that comes back to the head has made a step (`pass_steps`), so `passes` ends at the epilogue (`AtRet`), or at a stop. `TurnsTo` is `Turns` for any fact `Q` at the epilogue in the place of `AtRet`.

The call is one of a family `G` (`Turns`): a dispatch that sets the pool up goes on as the rebased call (`Ctx.rebase`), and is at the epilogue as that call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Walk prep reach body execDriver execInterp segMachine Dispatch pass_steps)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre StartPre DropsDone DispatchCounts)

@[expose] public section

/-- **4690**: the dispatch of `p` from `yp` merged, its outputs dropped, with the pool's state. -/
def Dispatched [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr),
    DropsDone c s t yp p n es' bl own σ tb st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem

/-- **What each pass that goes on keeps of the model's state at the loop's head** (`LoopBy`). -/
def PassKeeps [Host] (c : Ctx) (I : WalkState GPow → Prop) : Prop :=
  ∀ {s y w : WalkState GPow}, Walk (execInterp c.plan) .first s (.ok (true, y)) →
    body (execDriver c.plan) (segMachine c.plan) c.threads y (.cont w) → I s → I w

/-- **What the passes take of a call `c`**, at each pass: the placed code, the entry's facts, and the C library's and
the drops' contracts below the frame. -/
structure PassLib [Host] (c : Ctx) : Prop where
  placed : Placed code c.k
  pre : EntryPre c
  layout : Layout c
  free : FreeSpec c.rt (c.S + walkFrame)
  cpy : MemcpySpec c.rt (c.S + walkFrame)
  drop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)
  counts : DispatchCounts c

/-- **The two halves of a pass**, with `Q` at the epilogue, up to the stops `Stop`, where the loop's head has `I`. The call that runs is one of `G`: a pass that
sets the pool up goes on as another call (`Ctx.rebase`). `serial`: from the head to the dispatch, or to the end of a pass without one. `launch`: from the
dispatch through the workers, the merge and the drops, or to the return (a failed dispatch). The code returns only in a pass that ends the model's run (`LastPass`). -/
structure TurnsTo [Host] (Q : Ctx → MachineState → Prop) (G : Ctx → Prop) (I : WalkState GPow → Prop) (Stop : MachineState → Prop) : Prop where
  serial : ∀ {c s st}, G c → I s → Face44 c s st → Eventually (step1 Host.exe)
    (fun st' ↦ Face1873 c s st' ∨ AtHead c s st' ∨ (Q c st' ∧ LastPass c s) ∨ Stop st') st
  launch : ∀ {c s st}, G c → I s → Face1873 c s st → Eventually (step1 Host.exe)
    (fun st' ↦ (∃ c' t yp p n, G c' ∧ Dispatched c' s t yp p n st') ∨ (∃ c', G c' ∧ Q c' st' ∧ LastPass c' s) ∨ Stop st') st

/-- **The two halves of a pass**, with `AtRet` at the epilogue (`TurnsTo`). -/
abbrev Turns [Host] (G : Ctx → Prop) (I : WalkState GPow → Prop) (Stop : MachineState → Prop) : Prop := TurnsTo AtRet G I Stop

end

public section

variable [Host] {Q : Ctx → MachineState → Prop} {G : Ctx → Prop} {c : Ctx} {I : WalkState GPow → Prop} {Stop : MachineState → Prop} {s : WalkState GPow} {st : MachineState}

/-- **One pass**: back at the head with more steps, or the epilogue where the model's pass does not go on, or a stop. The call may be another one of `G` then. -/
theorem pass (hG : ∀ {c}, G c → PassLib c) (R : TurnsTo Q G I Stop) (hI : ∀ {c}, G c → PassKeeps c I) (hc : G c)
    (hs : I s) (h : Face44 c s st) : Eventually (step1 Host.exe) (fun st' ↦
      (∃ c' w, G c' ∧ (s.2.1.steps < w.2.1.steps ∧ s.2.1.steps < maxSteps) ∧ I w ∧ Face44 c' w st') ∨ (∃ c', G c' ∧ Q c' st' ∧ LastPass c' s) ∨ Stop st') st := by
  refine (R.serial hc hs h).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨y, w, es', bl, σ, tb, hw, hq, h1⟩ | h1 | h1
  · refine (R.launch hc hs h1).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨c', t, yp, p, n, hc', es', bl, own, σ, tb, hD, hP⟩ | h2
    swap
    · exact .done _ (.inr h2)
    have L := hG hc'
    obtain ⟨v, hpass, rfl⟩ := hD.pass
    refine (drops_head L.placed L.pre L.layout L.free L.cpy L.drop L.counts hD hP).mono fun st3 ⟨w, hdw, h3⟩ ↦ ?_
    have hb : body (execDriver c'.plan) (segMachine c'.plan) c'.threads t (.cont w) := ⟨_, hpass.prep, _, hdw, rfl⟩
    exact .inl ⟨c', w, hc', pass_steps hpass.walk hb, hI hc' hpass.walk hb hs, h3⟩
  · exact .done _ (.inl ⟨c, w, hc, pass_steps hw ⟨_, hq, rfl⟩, hI hc hw ⟨_, hq, rfl⟩ hs, es', bl, σ, tb, h1⟩)
  · exact .done _ (.inr (.inl ⟨c, hc, h1⟩))
  · exact .done _ (.inr (.inr h1))

/-- **All the passes**, from the loop's head to the epilogue of a call of `G`, or to a stop. -/
theorem passes (hG : ∀ {c}, G c → PassLib c) (R : TurnsTo Q G I Stop) (hI : ∀ {c}, G c → PassKeeps c I)
    (c : Ctx) (s : WalkState GPow) (st : MachineState) (hc : G c) (hs : I s) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', G c' ∧ Q c' st') ∨ Stop st') st := by
  refine (pass hG R hI hc hs h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨c', w, hc', hlt, hw, h1⟩ | ⟨c', hc', h1, -⟩ | h1
  · exact passes hG R hI c' w st1 hc' hw h1
  · exact .done _ (.inl ⟨c', hc', h1⟩)
  · exact .done _ (.inr h1)
termination_by maxSteps - s.2.1.steps
decreasing_by omega

/-- **`segments::run`**, from its entry as the call `c` to its epilogue as a call of `G`, or to a stop. -/
theorem segRun_passes {S0 off : Nat} {tbk cell : BitVec 64} (hG : ∀ {c}, G c → PassLib c) (R : TurnsTo Q G I Stop) (hI : ∀ {c}, G c → PassKeeps c I)
    (hcG : G c) (hpre : StartPre c) (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S)
    (htb : tbk = c.σ0.tls 0) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (h0 : I c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', G c' ∧ Q c' st') ∨ Stop st') ⟨c.m0, Host.addrOf c.k⟩ :=
  (segRun_head (hG hcG).placed hpre (hG hcG).layout hc hS htb hpool).bind fun st1 ⟨σ, h, _⟩ ↦
    passes hG R hI c c.x0 st1 hcG h0 ⟨[], c.bl0, σ, c.tb0, h⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.segRun_passes
