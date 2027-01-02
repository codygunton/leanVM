import ProverX64V3Clmul.Mle.EqEval.Site
import ProverX64V3Clmul.Mle.FillDbl.BlockLoop
import ProverX64V3Clmul.Mle.MleEval.Site
import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
import ProverX64V3Clmul.Mle.C1.Sites
import ProverAsm.Heavy

/-!
# C1.08: the statement and the theorem that proves it

`Deployment.C1.Target.C108FieldSites` is the statement of C1.08, written out. It is
`Deployment.C1.C108FieldSites` by definition (`c108_field_sites_eq`), so `c108FieldSites` proves it.
-/

namespace Deployment.C1.Target
open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Field

/-- **C1.08, the live field sites of four placed bodies.** Each site is an infix of the host program at its directive, and at each the
covering theorem holds at that directive of the placement: `eq_eval`'s product at `ke + 20` (`ScalarSite`, C1.02's `C102Scalar`),
`mle_eval`'s `mul_base` at `km + 199` (`BaseScaleSite`, `C102BaseScale`) and its row reductions at `km + 139` (`RowTailSite`, from
`MleEval.rowTail_spec`), `fill_eq_doubling`'s four-lane turn at `kd + 64` (`PackedSite`, `C102Packed`), `powers`' non-CLMUL reduction at
`kp + 85` (`PowersReduceSite`, `Powers.edgeA`). So a placement whose site computes another value than its covering theorem says does not
meet the text. These are directive cuts in the ingested programs, not linked byte offsets. Square and Frobenius sites, the packed scaling
site and the butterflies are `C108SquareFrobSites`, `C108PackedScalingSite` and C4's receivers; this inventory does not classify any other
site as dead. -/
def C108FieldSites [Host] (ke kd km kp : Nat) : Prop :=
  Placed MultilinearEqEval.code ke → Placed MultilinearFillEqDoubling.code kd →
  Placed MultilinearMleEval.code km → Placed FieldPowers.code kp →
  (ProverX64V3Clmul.Mle.EqEval.mulProg.IsInfixAt Host.prog (ke + 20) ∧ Deployment.C1.ScalarSite ke) ∧
  (ProverX64V3Clmul.Mle.MleEval.kProg.IsInfixAt Host.prog (km + 199) ∧ Deployment.C1.BaseScaleSite km) ∧
  (ProverX64V3Clmul.Mle.MleEval.rowTailProg.IsInfixAt Host.prog (km + 139) ∧ Deployment.C1.RowTailSite km) ∧
  (((MultilinearFillEqDoubling.code.drop 64).take 96).IsInfixAt Host.prog (kd + 64) ∧ Deployment.C1.PackedSite kd) ∧
  (((FieldPowers.code.drop 85).take 10).IsInfixAt Host.prog (kp + 85) ∧ Deployment.C1.PowersReduceSite kp)

/-- It is the statement that `Deployment.C1.c108FieldSites` proves. -/
theorem c108_field_sites_eq [Host] (ke kd km kp : Nat) :
    Deployment.C1.Target.C108FieldSites ke kd km kp = Deployment.C1.C108FieldSites ke kd km kp := rfl

/-- **The field sites** (C1.08). -/
theorem c108FieldSites [Host] (ke kd km kp : Nat) : Deployment.C1.Target.C108FieldSites ke kd km kp :=
  Deployment.C1.c108FieldSites ke kd km kp

#guard_axioms c108_field_sites_eq
#guard_axioms c108FieldSites

end Deployment.C1.Target
