import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverX64V3Clmul.Mle.C1.ScalarTarget
import ProverX64V3Clmul.Mle.C1.SitesTarget

/-!
# C1.02 (scalar) and C1.08 on the joint host

- C1.08 (`Deployment.C1.Target.C108FieldSites`): its premises are the placements of `eq_eval`, `fill_eq_doubling`,
  `mle_eval` and `powers`, which hold together on `hostS`; so the five cut fragments are in its program.
- C1.02 (scalar) (`Deployment.C1.Target.C102Scalar`): `eq_eval` is placed on `hostS`, and one state meets the cut's
  register premises: every vector register `0` but XMM0, which holds the spill table, and the general registers `0`;
  the factors are both `0`. So the product's cut is reached from it.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Witness ProverAsm.Witness.Place.Stand
open ProverX64V3Clmul.Field

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C1.08 on the joint host**: the four functions are placed, so the five fragments are in the program. -/
example : ∃ ke kd km kp, Placed MultilinearEqEval.code ke ∧ Placed MultilinearFillEqDoubling.code kd ∧
    Placed MultilinearMleEval.code km ∧ Placed FieldPowers.code kp ∧
    ProverX64V3Clmul.Mle.EqEval.mulProg.IsInfixAt Host.prog (ke + 20) ∧
    ProverX64V3Clmul.Mle.MleEval.kProg.IsInfixAt Host.prog (km + 199) ∧
    ProverX64V3Clmul.Mle.MleEval.rowTailProg.IsInfixAt Host.prog (km + 139) ∧
    ((MultilinearFillEqDoubling.code.drop 64).take 96).IsInfixAt Host.prog (kd + 64) ∧
    ((FieldPowers.code.drop 85).take 10).IsInfixAt Host.prog (kp + 85) := by
  obtain ⟨ke, he⟩ := placed_eqEval
  obtain ⟨kd, hd⟩ := placedS_Field_MultilinearFillEqDoubling
  obtain ⟨km, hm⟩ := placedS_Field_MultilinearMleEval
  obtain ⟨kp, hp⟩ := placed_powers
  exact ⟨ke, kd, km, kp, he, hd, hm, hp, Deployment.C1.Target.c108FieldSites ke kd km kp he hd hm hp⟩

/-- The state of the scalar product's cut: XMM0 holds the spill table, every other register `0`. -/
def mScalar : MachineData := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, zmms := { zmm0 := ProverAsm.FieldE.gSpill.zeroExtend 512 } }

/-- The factor that `mScalar`'s registers hold, `0`. -/
def zero192 : ProverAsm.FieldE.F192 := ⟨0, 0, 0⟩

/-- **C1.02 (scalar) on the joint host**: `eq_eval` is placed and `mScalar` meets the cut's premises with both factors
`zero192`, so the product's cut is reached. -/
example : ∃ k, Placed MultilinearEqEval.code k ∧
    (mScalar.zmms.get512 .mm1).lane 64 0 = zero192.c0 ∧ (mScalar.zmms.get512 .mm1).lane 64 1 = zero192.c1 ∧
    reg mScalar .r8 = zero192.c2 ∧ reg mScalar .r9 = zero192.c0 ∧ reg mScalar .r10 = zero192.c1 ∧
    reg mScalar .r11 = zero192.c2 ∧ (mScalar.zmms.get512 .mm0).lane 128 0 = ProverAsm.FieldE.gSpill ∧
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 69) ∧ s.data.dmem = mScalar.dmem ∧
      (ProverAsm.FieldE.F192.mk ((s.data.zmms.get512 .mm1).lane 64 0) ((s.data.zmms.get512 .mm1).lane 64 1)
        (reg s.data .r8)).toE = zero192.toE * zero192.toE) ⟨mScalar, Host.addrOf (k + 20)⟩ := by
  obtain ⟨k, hk⟩ := placed_eqEval
  have h1 : (mScalar.zmms.get512 .mm1).lane 64 0 = zero192.c0 := by decide +kernel
  have h2 : (mScalar.zmms.get512 .mm1).lane 64 1 = zero192.c1 := by decide +kernel
  have h3 : reg mScalar .r8 = zero192.c2 := by decide +kernel
  have h4 : reg mScalar .r9 = zero192.c0 := by decide +kernel
  have h5 : reg mScalar .r10 = zero192.c1 := by decide +kernel
  have h6 : reg mScalar .r11 = zero192.c2 := by decide +kernel
  have h7 : (mScalar.zmms.get512 .mm0).lane 128 0 = ProverAsm.FieldE.gSpill := by decide +kernel
  exact ⟨k, hk, h1, h2, h3, h4, h5, h6, h7,
    Deployment.C1.Target.c102Scalar k mScalar zero192 zero192 hk h1 h2 h3 h4 h5 h6 h7⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
