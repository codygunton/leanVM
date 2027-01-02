module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Inv.Confined
public import ProverX64V3Clmul.Field.Inv
import ProverAsm.Heavy

/-!
# `F64::inv` under a run (x86-64): the proof

`invE`: `Field.Inv.inv_specR`, whose bytes are the run's in each memory.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field

public section

/-- **`F64::inv` meets its contract under a run**, `frobenius` placed too. -/
theorem invE [Host] {ρ : RunCfg} (hR : ρ.Ok) {k kf : Nat} (hp : Placed F64Inv.code k) (hpF : Placed Gf264Frobenius.code kf) : InvE ρ := by
  intro m ⟨hpre, hin⟩
  have hin' : Field.Inv.InvIn (fun q ↦ ∀ d, ρ.Rd d q) (fun q ↦ ∀ d, ρ.Wr d q) m :=
    ⟨fun i hi ↦ ⟨fun d ↦ (hR.stk d _ (hin.stk _ (ProverAsm.Runtime.inRange_at _ hi))).1, fun d ↦ (hR.stk d _ (hin.stk _ (ProverAsm.Runtime.inRange_at _ hi))).2⟩,
      fun i hi d ↦ hin.frob d _ (ProverAsm.Runtime.inRange_at _ hi), fun i hi d ↦ hin.spill d _ (ProverAsm.Runtime.inRange_at _ hi)⟩
  exact hR.run _ _ ((Field.Inv.inv_specR (fun _ _ h ↦ .single h) hp hpF m ⟨hpre, hin'⟩).of_imp fun _ _ h ↦
    Kraken.Effects.AllAcc.mono (fun _ h ↦ h _) (fun _ h ↦ h _) h)

end

#guard_axioms invE

end ProverX64V3Clmul.Execute.SegWalk
