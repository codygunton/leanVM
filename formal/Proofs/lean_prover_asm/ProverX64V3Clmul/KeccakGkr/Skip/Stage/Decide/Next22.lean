module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways

/-! # The ways between the bodies in row `2`, slice groups `8` to `11`, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

theorem nextB_22 : ((List.range 4).all fun i ↦ (List.range 19).all fun k ↦ nextB 2 (8 + i) k) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
