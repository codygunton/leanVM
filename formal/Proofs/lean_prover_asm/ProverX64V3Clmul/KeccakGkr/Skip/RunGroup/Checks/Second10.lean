module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverAsm.Heavy

/-! # `run_group`'s second pass, walked vector by vector: group 1, word 0 of the cofactors -/

namespace ProverX64V3Clmul.KeccakGkr.Skip

public section

theorem second1_0 : step2Ok 1 0 = true := by
  decide +kernel

theorem second1_1 : step2Ok 1 1 = true := by
  decide +kernel

theorem second1_2 : step2Ok 1 2 = true := by
  decide +kernel

theorem second1_3 : step2Ok 1 3 = true := by
  decide +kernel

theorem second1_4 : step2Ok 1 4 = true := by
  decide +kernel

theorem second1_5 : step2Ok 1 5 = true := by
  decide +kernel

theorem second1_6 : step2Ok 1 6 = true := by
  decide +kernel

theorem second1_7 : step2Ok 1 7 = true := by
  decide +kernel

theorem second1_8 : step2Ok 1 8 = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Skip
