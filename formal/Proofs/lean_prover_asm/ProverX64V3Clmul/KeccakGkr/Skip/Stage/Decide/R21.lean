module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Checks
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Checks

/-! # The staging's chains of row `2`, slice groups `8` to `15`, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

public section

theorem groupOk_21 : (List.range 8).all (fun i ↦ groupOk 2 (8 + i)) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
