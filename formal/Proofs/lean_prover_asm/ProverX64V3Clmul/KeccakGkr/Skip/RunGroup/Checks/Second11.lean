module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverAsm.Heavy

/-! # `run_group`'s second pass, walked vector by vector: group 1, word 1 of the cofactors -/

namespace ProverX64V3Clmul.KeccakGkr.Skip

public section

theorem second1_9 : step2Ok 1 9 = true := by
  decide +kernel

theorem second1_10 : step2Ok 1 10 = true := by
  decide +kernel

theorem second1_11 : step2Ok 1 11 = true := by
  decide +kernel

theorem second1_12 : step2Ok 1 12 = true := by
  decide +kernel

theorem second1_13 : step2Ok 1 13 = true := by
  decide +kernel

theorem second1_14 : step2Ok 1 14 = true := by
  decide +kernel

theorem second1_15 : step2Ok 1 15 = true := by
  decide +kernel

theorem second1_16 : step2Ok 1 16 = true := by
  decide +kernel

theorem second1_17 : step2Ok 1 17 = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Skip
