module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways

/-! # The ways to and from the bodies in row `3`, slice groups `8` to `15`, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

theorem headB_31 : ((List.range 8).all fun i ↦ nextHeadB 3 (8 + i)) = true := by
  heavy_decide

theorem midB_31 : ((List.range 8).all fun i ↦ midB 3 (8 + i)) = true := by
  heavy_decide

theorem lastB_31 : ((List.range 8).all fun i ↦ lastB 3 (8 + i)) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
