module

public import Bridge.Elf.X64.Basic
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import ProverX64V3Clmul.Mle.EqEval.Site
public import ProverX64V3Clmul.Mle.MleEval.Site
public import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval

/-!
# C1.08: the field sites of four placed bodies, the statement

`C108FieldSites`: five instruction sequences are infixes of the host program at fixed directives of the placed `eq_eval`, `fill_eq_doubling`, `mle_eval` and `FieldPowers` bodies.
-/

namespace Deployment.C1
open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Field

@[expose] public section

/-- C1.08, concrete placements for the currently identified scalar product, packed
product/fused stores, and non-CLMUL reduction in serial powers. The placed caller and
callee bodies come from P.02. These are directive cuts in the ingested programs,
not linked byte offsets. Source: `EqEval/Exec.lean` (`mulProg_eq`, `load20`, `stepRet`);
`FillDbl/BlockLoop.lean` (`block_turn`); `Field/Powers/Loop.lean` (`edgeA`, `edgeB`),
`Field/Powers.lean` (`powers_spec`). A replacement fragment of the same length must
still match the original directives. C4's three butterfly receivers have whole
placed-walk evidence on `eb503720c4`: `ProverAsm.Commit.X64.RunLayers.Oct.oct_spec`,
`.Quad.quad_spec`, `.Lone.lone_spec` (`RunLayers/{Oct,Quad,Lone}/Spec.lean`);
`ProverAsm.Commit.X64.twiddle_correct` (`TwiddleCorrect.lean`) covers the table
calculation. Reuse those results at their separate bodies and retain each
receiver/table/stack obligation at its live caller. This inventory does not
classify unknown sites as dead: C9.06 and later C7/C8/C10 consumer-specific cuts
still need individual cut data. Square and Frobenius still need C1.02 machine cut
instantiations; `ProverAsm.FieldE.toE_square` and `toE_frobenius` are value lemmas
only. `MleEval/Site.lean` supplies the selected mixed product and reduction forms. -/
def C108FieldSites [Host] (ke kd km kp : Nat) : Prop :=
  Placed MultilinearEqEval.code ke → Placed MultilinearFillEqDoubling.code kd →
  Placed MultilinearMleEval.code km → Placed FieldPowers.code kp →
  ProverX64V3Clmul.Mle.EqEval.mulProg.IsInfixAt Host.prog (ke + 20) ∧
  ProverX64V3Clmul.Mle.MleEval.kProg.IsInfixAt Host.prog (km + 199) ∧
  ProverX64V3Clmul.Mle.MleEval.rowTailProg.IsInfixAt Host.prog (km + 139) ∧
  ((MultilinearFillEqDoubling.code.drop 64).take 96).IsInfixAt Host.prog (kd + 64) ∧
  ((FieldPowers.code.drop 85).take 10).IsInfixAt Host.prog (kp + 85)

end

end Deployment.C1
