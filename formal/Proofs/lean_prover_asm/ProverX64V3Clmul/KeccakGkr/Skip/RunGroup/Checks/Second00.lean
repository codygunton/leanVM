module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverAsm.Heavy

/-! # `run_group`'s second pass, walked vector by vector: group 0, word 0 of the cofactors -/

namespace ProverX64V3Clmul.KeccakGkr.Skip

public section

theorem second0_0 : step2Ok 0 0 = true := by
  decide +kernel

theorem second0_1 : step2Ok 0 1 = true := by
  decide +kernel

theorem second0_2 : step2Ok 0 2 = true := by
  decide +kernel

theorem second0_3 : step2Ok 0 3 = true := by
  decide +kernel

theorem second0_4 : step2Ok 0 4 = true := by
  decide +kernel

theorem second0_5 : step2Ok 0 5 = true := by
  decide +kernel

theorem second0_6 : step2Ok 0 6 = true := by
  decide +kernel

theorem second0_7 : step2Ok 0 7 = true := by
  decide +kernel

theorem second0_8 : step2Ok 0 8 = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Skip
