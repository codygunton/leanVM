module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Body
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Body

/-! # The embedding's vector in YMM0, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

theorem embedV_3 : embedV .mm0 = some (embHalfS (v4 30014)).2 := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
