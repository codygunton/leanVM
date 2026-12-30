module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverAsm.Heavy

/-! # `run_group`'s prologue and the sums of packs, walked: group 0 -/

namespace ProverX64V3Clmul.KeccakGkr.Skip

public section

theorem head90_0 : step90Ok 0 = true := by
  decide +kernel

theorem head90m_0 : step90mOk 0 = true := by
  decide +kernel

theorem head92_0 : step92Ok 0 = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Skip
