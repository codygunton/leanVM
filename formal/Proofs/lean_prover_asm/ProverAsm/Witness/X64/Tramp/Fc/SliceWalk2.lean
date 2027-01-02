module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
public meta import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
import ProverAsm.Heavy

/-!
# The slice's swap loop for `j = 2` (`435 → 466`)

In a module of its own, to bound the memory of its kernel checks
(`ProverAsm.Witness.X64.Tramp.Fc.SliceWalks`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk sw2 := run fcCode (jumpTable fcCode) [466] 435 (stageS fcT stRegs)

theorem sw2_next : NextOk fcT sw2.S0 stRegs [] 864 1376 = true := by heavy_decide

theorem sw2_src0 : SrcIs sw2.S0 864 864 (swapSrc 8 2) (chunk8 0) = true := by heavy_decide
theorem sw2_src1 : SrcIs sw2.S0 864 864 (swapSrc 8 2) (chunk8 1) = true := by heavy_decide
theorem sw2_src2 : SrcIs sw2.S0 864 864 (swapSrc 8 2) (chunk8 2) = true := by heavy_decide
theorem sw2_src3 : SrcIs sw2.S0 864 864 (swapSrc 8 2) (chunk8 3) = true := by heavy_decide
theorem sw2_src4 : SrcIs sw2.S0 864 864 (swapSrc 8 2) (chunk8 4) = true := by heavy_decide
theorem sw2_src5 : SrcIs sw2.S0 864 864 (swapSrc 8 2) (chunk8 5) = true := by heavy_decide
theorem sw2_src6 : SrcIs sw2.S0 864 864 (swapSrc 8 2) (chunk8 6) = true := by heavy_decide
theorem sw2_src7 : SrcIs sw2.S0 864 864 (swapSrc 8 2) (chunk8 7) = true := by heavy_decide

theorem sw2_src : ∀ i < 8, SrcIs sw2.S0 864 864 (swapSrc 8 2) (chunk8 i) = true :=
  chunks_of sw2_src0 sw2_src1 sw2_src2 sw2_src3 sw2_src4 sw2_src5 sw2_src6 sw2_src7

theorem sw2_keeps : Keeps sw2.S0 sKeep = true := by heavy_decide

end

end ProverAsm.Witness.X64.Tramp.Fc
