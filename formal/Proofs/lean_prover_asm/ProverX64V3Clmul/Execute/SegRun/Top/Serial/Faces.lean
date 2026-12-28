module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Checks
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.NoReady
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ReadyFor
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoWalk
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# `segments::run`'s serial part (x86-64): the facts at the cuts between its four parts

One pass, from the loop's head at the model's `s`:

| Part | From | To |
|---|---|---|
| the walks to iterations 1 and 2 | `Face44` | `Face373` |
| iteration 2's cursors, the steps | `Face373` | `Face704` |
| `predict`, the qualification | `Face704` | `Face1123` |
| the checked iterations, `reserve`, `grow_to` | `Face1123` | `Face1873` |

The model's pass from `s` dispatches (`Dispatches c s`); the code's other ways out of the pass are excluded by that (`NoReady`). So a part ends in its
face, or the process ends at a failed allocation (`Reach`; no wider stop). `s` is the same in all the parts. `Dispatches c s` is a premise of each part.
It also bounds the marked stream (`shortAt_of_ready`), so no part takes a bound on a stream.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Walk prep execDriver execInterp)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **The model's pass from `s` dispatches.** -/
def Dispatches [Kraken.Labels] (c : Ctx) (s : WalkState GPow) : Prop :=
  ∃ (y : WalkState GPow) (p : Prediction Arg) (n : Nat) (v : WalkState GPow), Walk (execInterp c.plan) .first s (.ok (true, y)) ∧
    prep (execDriver (T := GPow) c.plan) c.threads y (.ready p n v)

/-- **A part of the pass**: to `Q`, or to a failed allocation. -/
def Reach [Host] (Q : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ Q st' ∨ AllocAbort st') st

variable [Host] (c : Ctx) (s : WalkState GPow)

/-- **373**: the return of the walk to iteration 2. -/
def Face373 (st : MachineState) : Prop := ∃ es' : List ProverAsm.Model.Trace.Emit, Two373 c s es' st

/-- **704**: the head of `predict`'s loop, no offset done. -/
def Face704 (st : MachineState) : Prop :=
  ∃ (X : PredX) (σ : RtState) (g : Nat → BitVec 64), X.s = s ∧ PredAt704 c X 0 [] σ g st

/-- **1123**: iteration `k`'s check next; the third part ends at `k = 3`. -/
def Face1123 (k : Nat) (st : MachineState) : Prop :=
  ∃ (t u : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr), Checks c k s t u p n es' bl own σ tb st

/-- **1873**: the dispatch next, with the pool's state. -/
def Face1873 (st : MachineState) : Prop :=
  ∃ (t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr), Ready c s t yp p n es' bl own σ tb st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
