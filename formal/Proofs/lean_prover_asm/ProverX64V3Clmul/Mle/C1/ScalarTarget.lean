import ProverX64V3Clmul.Mle.EqEval.Site
import ProverX64V3Clmul.Mle.FillDbl.BlockLoop
import ProverX64V3Clmul.Mle.MleEval.Site
import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
import ProverX64V3Clmul.Mle.C1.Scalar
import ProverAsm.Heavy

/-!
# C1.02 (scalar)'s fixed text against `c102Scalar`

`Deployment.C1.Target.C102Scalar` is the fixed text of C1.02 (scalar), under its file's imports and opens. It is
`Deployment.C1.C102Scalar` by definition (`c102_scalar_eq`), so `c102Scalar` proves it.
-/

namespace Deployment.C1.Target
open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Field

/-- C1.02 (scalar), `gf2_64x3.rs` and `multilinear.rs`: the product at `eq_eval` directives
20–68. XMM1 holds limbs 0/1 and R8 limb 2; the factor is in R9–R11. The caller supplies
exactly the spill table in XMM0 and reaches this cut with the live operands, not just an
algebraic equality about a reconstructed product. Existing local proof: `EqEval.Site.lean`,
`ProverX64V3Clmul.Mle.EqEval.mul_spec`; the actual use is `EqEval.Proof.lean` (`iter`). -/
def C102Scalar [Host] : Prop :=
  ∀ k (m : MachineData) (a b : ProverAsm.FieldE.F192),
    Placed MultilinearEqEval.code k →
    (m.zmms.get512 .mm1).lane 64 0 = a.c0 →
    (m.zmms.get512 .mm1).lane 64 1 = a.c1 →
    reg m .r8 = a.c2 → reg m .r9 = b.c0 → reg m .r10 = b.c1 → reg m .r11 = b.c2 →
    (m.zmms.get512 .mm0).lane 128 0 = ProverAsm.FieldE.gSpill →
    Eventually (step1 Host.exe) (fun s =>
      s.pc = Host.addrOf (k + 69) ∧ s.data.dmem = m.dmem ∧
      (ProverAsm.FieldE.F192.mk ((s.data.zmms.get512 .mm1).lane 64 0)
        ((s.data.zmms.get512 .mm1).lane 64 1) (reg s.data .r8)).toE = a.toE * b.toE)
      ⟨m, Host.addrOf (k + 20)⟩


/-- The fixed text is the statement that `ProverX64V3Clmul.Mle.C1.c102Scalar` proves. -/
theorem c102_scalar_eq [Host] : Deployment.C1.Target.C102Scalar = Deployment.C1.C102Scalar := rfl

/-- **`eq_eval`'s product**, in its fixed text. -/
theorem c102Scalar [Host] : Deployment.C1.Target.C102Scalar := ProverX64V3Clmul.Mle.C1.c102Scalar

#guard_axioms c102_scalar_eq
#guard_axioms c102Scalar

end Deployment.C1.Target
