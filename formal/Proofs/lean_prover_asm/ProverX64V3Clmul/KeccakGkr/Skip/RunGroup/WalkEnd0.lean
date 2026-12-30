module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Templates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Templates

/-!
# `run_group`'s two passes, walked: group 0

The walks from `b92` (`plan`) to `b124`, from `T92 0`, and what is read of their last template.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

public section

theorem endOk0 : endOk 0 = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip
