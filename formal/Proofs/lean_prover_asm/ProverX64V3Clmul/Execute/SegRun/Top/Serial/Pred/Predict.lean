module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Ratio
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Push
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.End

/-!
# `segments::run`'s serial part (x86-64): `predict`, from its loop's head

`predict_step`: from `PredAt704` (704) to `Checks 3` (1123), or back to the loop's head from iteration 2 (`Quit`), or a failed allocation in the
arguments' `grow_one` ends the process (`AllocAbort`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)

@[expose] public section

/-- **Where `predict` and the qualification end.** -/
def PredEnd [Host] (c : Ctx) (X : PredX) (st : MachineState) : Prop :=
  (∃ p own σ', Checks c 3 X.s X.y X.u p X.n X.es' X.bl own σ' X.tb st) ∨ Quit c X.y X.u X.es' X.bl X.tb st ∨ AllocAbort st

end

public section

variable [Host] {c : Ctx} {X : PredX} (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c)
  (hfree : FreeSpec c.rt (c.S + walkFrame))
  (hgrow : GrowOneAbortFor argGrowOneSym 48 8 c.rt (c.S + walkFrame))
  (hinv : Spec (Kraken.Labels.label! invSym) Field.Inv.InvPre Field.Inv.InvPost) (hM : PredM c X)
include hp hpre hL hfree hgrow hinv hM

/-- **`predict`'s loop** from the offset `o`: by the offsets left. -/
theorem loop_step : ∀ (n o : Nat) (a : List Arg) (σ : RtState) (g : Nat → BitVec 64) (st : MachineState),
    X.f1.length - o = n → AtP c X pl o a σ g st → Eventually (step1 Host.exe) (PredEnd c X) st := by
  intro n
  induction n with
  | zero =>
    intro o a σ g st hn h
    have := h.loop.oLt
    omega
  | succ n ih =>
    intro o a σ g st hn h
    have kn : ∀ st', Quit c X.y X.u X.es' X.bl X.tb st' → PredEnd c X st' := fun _ h ↦ .inr (.inl h)
    have ke : ∀ a' σ' g' st', AtE c X pe a' σ' g' st' → Eventually (step1 Host.exe) (PredEnd c X) st' :=
      fun a' σ' g' st' h' ↦ end_step hp hpre hL hM hfree h' (fun p own σ' st' h ↦ .inl ⟨p, own, σ', h⟩) kn
    have kl : ∀ a' σ' g' st', o + 1 < X.f1.length → AtP c X pl (o + 1) a' σ' g' st' →
        Eventually (step1 Host.exe) (PredEnd c X) st' := fun a' σ' g' st' ho h' ↦
      ih (o + 1) a' σ' g' st' (by omega) h'
    refine pl_step hp hpre hL hM h rfl (fun g' st' h1 h2 h3 ↦ ?_) fun g' st' h1 h2 h3 ↦ ?_
    · exact pv_step hp hpre hL hM hfree kn ke kl h1 h2 rfl h3
    · refine pc2_step hp hpre hL hM hfree kn ke kl h1 h2 rfl rfl h3 fun g2 st2 h4 h5 ↦ ?_
      exact rq_step hp hpre hL hM hfree kn (fun r σ3 g3 st3 h6 h7 h8 ↦
        ag_step hp hpre hL hM hgrow h6 h7 h8 (fun _ h ↦ .inr (.inr h)) ke kl) rfl rfl hinv h4 h5

omit hM in
/-- **`predict` and the qualification**: from the head of `predict`'s loop (704) at its start. Premises: `free`'s and `grow_one`'s
contracts at the function's stack, `F64::inv`'s. -/
theorem predict_step {σ : RtState} {g : Nat → BitVec 64} {st : MachineState} (h : PredAt704 c X 0 [] σ g st) :
    Eventually (step1 Host.exe) (PredEnd c X) st :=
  loop_step hp hpre hL hfree hgrow hinv h.model _ 0 [] σ g st rfl
    ⟨⟨h.at2, h.baseG, h.df, h.sofar, h.apart, h.site, going_of_pre h.pre⟩,
      ⟨h.ghosts, h.data, h.oLt, h.g156, h.g157, h.args, h.aLen, h.aCap, h.aEl, h.g153, h.g154, h.g155⟩⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.predict_step
