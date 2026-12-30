module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverAsm.Heavy

/-! # `run_group`'s second pass, walked vector by vector: group 0, word 1 of the cofactors -/

namespace ProverX64V3Clmul.KeccakGkr.Skip

public section

theorem second0_9 : step2Ok 0 9 = true := by
  decide +kernel

theorem second0_10 : step2Ok 0 10 = true := by
  decide +kernel

theorem second0_11 : step2Ok 0 11 = true := by
  decide +kernel

theorem second0_12 : step2Ok 0 12 = true := by
  decide +kernel

theorem second0_13 : step2Ok 0 13 = true := by
  decide +kernel

theorem second0_14 : step2Ok 0 14 = true := by
  decide +kernel

theorem second0_15 : step2Ok 0 15 = true := by
  decide +kernel

theorem second0_16 : step2Ok 0 16 = true := by
  decide +kernel

theorem second0_17 : step2Ok 0 17 = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Skip
