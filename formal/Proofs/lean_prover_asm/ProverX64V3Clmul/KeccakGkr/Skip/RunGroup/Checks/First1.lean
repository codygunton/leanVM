module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverAsm.Heavy

/-! # `run_group`'s first pass, walked vector by vector: group 1 -/

namespace ProverX64V3Clmul.KeccakGkr.Skip

public section

theorem first1_0 : step1Ok 1 0 = true := by
  decide +kernel

theorem first1_1 : step1Ok 1 1 = true := by
  decide +kernel

theorem first1_2 : step1Ok 1 2 = true := by
  decide +kernel

theorem first1_3 : step1Ok 1 3 = true := by
  decide +kernel

theorem first1_4 : step1Ok 1 4 = true := by
  decide +kernel

theorem first1_5 : step1Ok 1 5 = true := by
  decide +kernel

theorem first1_6 : step1Ok 1 6 = true := by
  decide +kernel

theorem first1_7 : step1Ok 1 7 = true := by
  decide +kernel

theorem first1_8 : step1Ok 1 8 = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Skip
