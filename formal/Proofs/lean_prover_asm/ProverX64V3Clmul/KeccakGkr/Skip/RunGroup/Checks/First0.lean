module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverAsm.Heavy

/-! # `run_group`'s first pass, walked vector by vector: group 0 -/

namespace ProverX64V3Clmul.KeccakGkr.Skip

public section

theorem first0_0 : step1Ok 0 0 = true := by
  decide +kernel

theorem first0_1 : step1Ok 0 1 = true := by
  decide +kernel

theorem first0_2 : step1Ok 0 2 = true := by
  decide +kernel

theorem first0_3 : step1Ok 0 3 = true := by
  decide +kernel

theorem first0_4 : step1Ok 0 4 = true := by
  decide +kernel

theorem first0_5 : step1Ok 0 5 = true := by
  decide +kernel

theorem first0_6 : step1Ok 0 6 = true := by
  decide +kernel

theorem first0_7 : step1Ok 0 7 = true := by
  decide +kernel

theorem first0_8 : step1Ok 0 8 = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Skip
