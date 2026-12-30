module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways

/-! # The ways to and from the bodies in row `2`, slice groups `0` to `7`, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

theorem headB_20 : ((List.range 8).all fun i ↦ nextHeadB 2 (0 + i)) = true := by
  heavy_decide

theorem midB_20 : ((List.range 8).all fun i ↦ midB 2 (0 + i)) = true := by
  heavy_decide

theorem lastB_20 : ((List.range 8).all fun i ↦ lastB 2 (0 + i)) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
