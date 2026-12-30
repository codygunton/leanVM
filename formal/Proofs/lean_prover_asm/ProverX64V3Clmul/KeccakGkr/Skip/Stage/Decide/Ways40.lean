module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways

/-! # The ways to and from the bodies in row `4`, slice groups `0` to `7`, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

theorem headB_40 : ((List.range 8).all fun i ↦ nextHeadB 4 (0 + i)) = true := by
  heavy_decide

theorem midB_40 : ((List.range 8).all fun i ↦ midB 4 (0 + i)) = true := by
  heavy_decide

theorem lastB_40 : ((List.range 8).all fun i ↦ lastB 4 (0 + i)) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
