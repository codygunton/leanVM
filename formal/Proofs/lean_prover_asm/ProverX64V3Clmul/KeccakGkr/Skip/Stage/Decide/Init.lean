module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Checks
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Checks

/-! # The staging's first chain and `run_group`'s last template, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

theorem check90_init : check90 T51 b51Offset (.at :: groupPlan 0 0) 0 0 0 = true := by
  heavy_decide

theorem tendOk_all : tendOk 0 = true ∧ tendOk 1 = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
