module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
public meta import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
import ProverAsm.Heavy

/-!
# The slice's `vpshufb` fix and `transpose4` (`495 → 635`)

In a module of its own, to bound the memory of its kernel checks
(`ProverAsm.Witness.X64.Tramp.Fc.SliceWalks`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk swF := run fcCode (jumpTable fcCode) [635] 495 (stageS fcT stRegs)

theorem swF_next : NextOk fcT swF.S0 (stRegs ++ [(.rdi, .lit 0)]) [] 96 1376 = true := by
  heavy_decide

theorem swF_src0 : SrcIs swF.S0 352 864 fixSrc (chunk8 0) = true := by heavy_decide
theorem swF_src1 : SrcIs swF.S0 352 864 fixSrc (chunk8 1) = true := by heavy_decide
theorem swF_src2 : SrcIs swF.S0 352 864 fixSrc (chunk8 2) = true := by heavy_decide
theorem swF_src3 : SrcIs swF.S0 352 864 fixSrc (chunk8 3) = true := by heavy_decide
theorem swF_src4 : SrcIs swF.S0 352 864 fixSrc (chunk8 4) = true := by heavy_decide
theorem swF_src5 : SrcIs swF.S0 352 864 fixSrc (chunk8 5) = true := by heavy_decide
theorem swF_src6 : SrcIs swF.S0 352 864 fixSrc (chunk8 6) = true := by heavy_decide
theorem swF_src7 : SrcIs swF.S0 352 864 fixSrc (chunk8 7) = true := by heavy_decide

theorem swF_src : ∀ i < 8, SrcIs swF.S0 352 864 fixSrc (chunk8 i) = true :=
  chunks_of swF_src0 swF_src1 swF_src2 swF_src3 swF_src4 swF_src5 swF_src6 swF_src7

theorem swF_keeps : Keeps swF.S0 sKeep = true ∧ writesWithin swF.S0 sLim = true := by heavy_decide

end

end ProverAsm.Witness.X64.Tramp.Fc
