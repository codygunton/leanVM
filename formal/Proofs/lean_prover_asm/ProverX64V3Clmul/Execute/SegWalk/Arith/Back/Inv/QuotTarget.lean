import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Proof
import ProverAsm.Heavy

/-!
# C1.03, the inverse through the norm: the statements of `quot_toE` and of the quotient's `inv_spec`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C1.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegWalk ProverX64V3Clmul.Execute.SegWalk.Arith.Back

/-- **C1.03, the norm on limbs.** The text was not fixed in advance: it repeats the landed statement.

The product `m` of two Frobenius images of `k`, the `F64` inverse `i` of the first limb of `k · m` (the norm), and `m · i` give `c · k⁻¹` as the
field has it. It is algebra on limbs and says nothing of the machine. -/
def normQuotient : Prop :=
  ∀ {k c m t q : F192} {i : BitVec 64}, m = mul k.frobenius k.frobenius.frobenius → i = inv64 (mul k m).c0 → t = mulBase m i → q = mul c t →
    q.toE = c.toE * k.toE⁻¹

/-- **C1.03, the norm in the machine code.** The text was not fixed in advance: it repeats the landed statement.

In the segment walk's `MUL` handler, the run from 8641 to 8805 leaves `c · k⁻¹` for `k ≠ 0` (`InvSpec`), by the way through the norm and one call
of `F64::inv` (`InvE`), or ends at a stop of the walk. It is one of the places where the inverse is inlined: `F192`'s inverse in the prediction
(`Pred/Ratio.lean`), in the serial walk (`BackQuot.lean`) and in the hint (`Inverse/VRun.lean`) have their own theorems. -/
def normQuotientRun : Prop :=
  ∀ [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx}, ρ.Ok → HIn ρ c.toHCtx → Placed ProverX64V3Clmul.Execute.SegmentsSegment.code k → InvE ρ →
    ProverX64V3Clmul.Field.Inv.invStack ≤ c.S → InvSpec ρ k c

theorem normQuotient_eq : normQuotient = type_of% @ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.quot_toE := rfl

theorem normQuotient_holds : normQuotient := @ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.quot_toE

theorem normQuotientRun_eq : normQuotientRun = type_of% @ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.inv_spec := rfl

theorem normQuotientRun_holds : normQuotientRun := @ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.inv_spec

/-- **C1.03, the inverse through the norm, on limbs and in the segment walk.** The row of the work plan names one text for the two statements above. -/
def normInverse : Prop := normQuotient ∧ normQuotientRun

theorem normInverse_holds : normInverse := ⟨normQuotient_holds, normQuotientRun_holds⟩

end

#guard_axioms normQuotient_eq
#guard_axioms normQuotient_holds
#guard_axioms normQuotientRun_eq
#guard_axioms normQuotientRun_holds
#guard_axioms normInverse_holds

end Deployment.C1.Target
