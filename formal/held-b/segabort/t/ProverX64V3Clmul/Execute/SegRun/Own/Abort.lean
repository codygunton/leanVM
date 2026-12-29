module

public import ProverX64V3Clmul.Execute.SegRun.Own.FinStep
public import ProverX64V3Clmul.Execute.LibSpecs
import ProverAsm.Heavy

/-!
# `Prediction::own` (x86-64) from its entry to its return

- `own_run`: under any run (`On`), with the table of cuts (`node`, `fact`, `heap`) by `Cfg.spec2R`, each step lowering the measure `μ`;
- `own_abort`: as a call of the program (`OwnPre`, `OwnPost`), whose only stop is a failed allocation, from the runtime's contracts; `own_of_lib`: from the C library's (`LibSpecs`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionOwn (code)
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)

public section

variable [Host] {k : Nat} {ρ : RunCfg} {A : Type}

/-- **Every cut's step.** -/
theorem step (hp : Placed code k) {c : Call A} (he : Entry c) (hρ : On ρ c) (j : Nat) (g : Nat → BitVec 64)
    (st : MachineState) (hA : At2 k c.m0 frameSize (Out c) (heap c j) (node j) (fact c j) g st c.fr.rel) : Goal ρ k c j g st :=
  match j, hA with
  | 0, hA => entry_step hp he hρ hA
  | 1, hA => allocA_step he hρ hA hp
  | 2, hA => vecA_step he hρ hA hp
  | 3, hA => oneA_step he hρ hA hp
  | 4, hA => allocB_step he hρ hA hp
  | 5, hA => vecB_step he hρ hA hp
  | 6, hA => oneB_step he hρ hA hp
  | 7, hA => fin_step he hρ hA hp
  | _ + 8, hA => tail_step he hρ hA hp

/-- **`Prediction::own` in a run.** -/
theorem own_run (hp : Placed code k) {c : Call A} (he : Entry c) (hρ : On ρ c) :
    Eventually ρ.tr (Q ρ c) ⟨c.m0, Kraken.label! PredictionOwn.entryLabel⟩ := by
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact Cfg.spec2R node (heap c) (fact c) (μ c) (step hp he hρ) (j := 0) (entry_at he)

/-- **`Prediction::own` meets its contract** (`OwnSpec`) and stops only at a failed allocation; `hok`: `seq_ok`. -/
theorem own_abort (hp : Placed code k) {rt : Runtime} {S : Nat} (hok : (seqCfg rt).Ok) (hS : rt.budget ≤ S) (σ : RtState)
    (p : ProverAsm.Model.Segments.Prediction A) (hc hd : ProverAsm.Statement.TranscriptTier.VecHdr) :
    SpecOrAbort (Kraken.label! PredictionOwn.entryLabel) (OwnPre rt S σ p hc hd) (OwnPost rt S σ p) := fun m0 hpre ↦
  own_run (ρ := { seqCfg rt with Stp := AllocAbort }) (c := ⟨rt, S, σ, p, hc, hd, m0⟩) hp hpre
    { ok := hok.withStp fun _ h _ ↦ .inr h
      abort := fun _ h ↦ h
      rt := rfl
      budget := hS
      stk := fun _ _ ↦ trivial
      out := fun _ _ _ ↦ ⟨trivial, trivial⟩
      pred := fun _ _ _ ↦ trivial
      curs := fun _ _ _ ↦ trivial
      dcur := fun _ _ _ ↦ trivial
      low := fun _ _ _ ↦ trivial
      thaw := fun _ _ _ _ h ↦ h }

/-- **`own_abort`** from the C library's contracts with `S0` bytes of stack. -/
theorem own_of_lib (hp : Placed code k) {rt : Runtime} {S0 S : Nat} (hL : LibSpecs rt S0) (hS : S0 ≤ S) (σ : RtState)
    (p : ProverAsm.Model.Segments.Prediction A) (hc hd : ProverAsm.Statement.TranscriptTier.VecHdr) :
    SpecOrAbort (Kraken.label! PredictionOwn.entryLabel) (OwnPre rt S σ p hc hd) (OwnPost rt S σ p) := fun m h ↦
  own_abort (rt := rt.withBudget S0) hp hL.seqOk hS σ p hc hd m
    ⟨h.rt, h.df, h.align, h.pred, h.out, h.outNoWrap, h.outStack, h.outOwn, h.outGot, h.predArea, h.cursArea, h.dcurArea, h.low, h.lowBytes,
      h.outPred, h.outCurs, h.outDcur, h.outLow, h.a2, h.b2, h.cursors⟩

end

end ProverX64V3Clmul.Execute.SegRun.Own

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Own.own_of_lib
