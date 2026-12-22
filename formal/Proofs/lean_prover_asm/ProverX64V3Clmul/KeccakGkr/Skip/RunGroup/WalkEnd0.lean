module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Walk91
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Walk91

/-!
# `run_group`'s two passes, walked: group 0

The walks from `b92` (`plan`) to `b124`, from `T92 0`; their last template `TendG0` a literal.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

set_option Elab.async false

set_option maxRecDepth 20000 in
cut_lit TendG0 := chainEndT (T92 0) b92Offset plan

public section

theorem chainEnd0 : chainRG (T92 0) b92Offset plan = some (TendG0, b124Offset) := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip
