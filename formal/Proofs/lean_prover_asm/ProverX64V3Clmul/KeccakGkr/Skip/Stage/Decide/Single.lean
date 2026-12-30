module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Ways

/-! # The embedding's walk, the stores, the first and the last way, decided -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

theorem embedB_ok : embedB = true := by
  heavy_decide

theorem storeB_all : ((List.range 5).all fun x ↦ (List.range 4).all fun s ↦ storeB x s) = true := by
  heavy_decide

theorem headB_51 : headB N51 341 0 0 = true := by
  heavy_decide

theorem endB_ok : endB = true := by
  heavy_decide

theorem tendOk_all : tendOk 0 = true ∧ tendOk 1 = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
