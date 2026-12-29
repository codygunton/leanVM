module

public import ProverX64V3Clmul.Execute.SegRun.Own.Abort
public import ProverX64V3Clmul.Execute.SegRun.Worker.RunIn
import ProverAsm.Heavy

/-!
# `Prediction::own` on x86-64 meets its contract under a run

`own_specE`: placed anywhere, in a run `ρ`, with the runtime's budget of stack, `Prediction::own` returns as `OwnPost` says or stops
where `ρ` may (`OwnE`): it stops only on an allocation failure. `malloc` and `free` are `ρ`'s (`RunCfg.Ok`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionOwn (code)

public section

variable [Host] {k : Nat} {ρ : RunCfg}

/-- **`Prediction::own` meets its contract under the run `ρ`.** -/
theorem own_specE (hp : Placed code k) {A : Type} (hR : ρ.Ok) {S : Nat} (hS : ρ.rt.budget ≤ S) :
    Worker.OwnE (A := A) ρ ρ.rt S := by
  intro σ p hc hd m0 ⟨hpre, hin⟩
  let c : Call A := ⟨ρ.rt, S, σ, p, hc, hd, m0⟩
  have he : Entry c := hpre
  have hρ : On ρ c := ⟨hR.withStp fun _ h _ ↦ .inr h, fun st h ↦ hR.stop st h.1 h.2, rfl, hS, hin.stk, hin.out, hin.pred, hin.curs, hin.dcur, hin.low, hin.thaw⟩
  exact own_run hp he hρ

end

#guard_axioms own_specE

end ProverX64V3Clmul.Execute.SegRun.Own
