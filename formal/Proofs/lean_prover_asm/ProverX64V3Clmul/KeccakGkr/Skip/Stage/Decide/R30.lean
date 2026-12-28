module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Checks
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Checks

/-! # The staging's chains of row `3`, slice groups `0` to `7`, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

public section

theorem groupOk_30 : (List.range 8).all (fun i ↦ groupOk 3 (0 + i)) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
