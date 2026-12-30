module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverAsm.Heavy

/-! # `run_group`'s prologue and the sums of packs, walked: group 1 -/

namespace ProverX64V3Clmul.KeccakGkr.Skip

public section

theorem head90_1 : step90Ok 1 = true := by
  decide +kernel

theorem head90m_1 : step90mOk 1 = true := by
  decide +kernel

theorem head92_1 : step92Ok 1 = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Skip
