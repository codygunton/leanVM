module

public import ProverX64V3Clmul.Execute.SegRun.Own.FinStep

/-!
# `Prediction::own` on x86-64 meets its contract

`own_spec`: placed anywhere, with the runtime's `malloc` and `free` meeting their contracts,
`Prediction::own` returns as `OwnPost` says or stops on an allocation failure (`OwnSpec`). The proof
walks the table of cuts
(`node`, `fact`, `heap`) by `Cfg.spec2`, each step lowering the measure `μ`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionOwn (code)

public section

variable [Host] {k : Nat}

/-- **Every cut's step.** -/
theorem step (hp : Placed code k) {A : Type} {c : Call A} (he : Entry c)
    (hmal : MallocSpec c.rt c.S) (hfree : FreeSpec c.rt c.S) (j : Nat) (g : Nat → BitVec 64)
    (st : MachineState) (hA : At2 k c.m0 frameSize (Out c) (heap c j) (node j) (fact c j) g st) :
    Goal k c j g st :=
  match j, hA with
  | 0, hA => entry_step hp he hmal hA
  | 1, hA => allocA_step he hA hp
  | 2, hA => vecA_step he hmal hA hp
  | 3, hA => oneA_step he hmal hA hp
  | 4, hA => allocB_step he hA hp
  | 5, hA => vecB_step he hA hp
  | 6, hA => oneB_step he hA hp
  | 7, hA => fin_step he hfree hA hp
  | _ + 8, hA => tail_step he hfree hA hp

/-- **`Prediction::own` meets its contract**, the runtime's `malloc` and `free` meeting theirs. -/
theorem own_spec (hp : Placed code k) {A : Type} {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hfree : FreeSpec rt S) : OwnSpec (A := A) rt S := by
  intro σ p hc hd m0 hpre
  let c : Call A := ⟨rt, S, σ, p, hc, hd, m0⟩
  have he : Entry c := hpre
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact Cfg.spec2 node (heap c) (fact c) (μ c) (step hp he hmal hfree) (j := 0) (entry_at he)

end

end ProverX64V3Clmul.Execute.SegRun.Own
