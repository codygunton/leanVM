module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Walk91
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Tend0
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Walk91
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Tend0

/-!
# `run_group`'s two passes, walked: group 0

The walks from `b92` (`plan`) to `b124`, from `T92 0`; their last template `TendG0` a literal
(`RunGroup/Tend0.lean`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

theorem chainEnd0 : chainRG (T92 0) b92Offset plan = some (TendG0, b124Offset) := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip
