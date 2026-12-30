module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Body
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Body

/-! # The embedding's vector in YMM1, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

theorem embedV_2 : embedV .mm1 = some (embHalfS (v4 30014)).1 := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
