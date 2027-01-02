module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
public meta import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
import ProverAsm.Heavy

/-!
# The slice's swap loop for `j = 1` (`466 → 495`)

In a module of its own, to bound the memory of its kernel checks
(`ProverAsm.Witness.X64.Tramp.Fc.SliceWalks`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk sw1 := run fcCode (jumpTable fcCode) [495] 466 (stageS fcT stRegs)

theorem sw1_next : NextOk fcT sw1.S0 stRegs [] 864 1376 = true := by heavy_decide

theorem sw1_src0 : SrcIs sw1.S0 864 864 (swapSrc 4 1) (chunk8 0) = true := by heavy_decide
theorem sw1_src1 : SrcIs sw1.S0 864 864 (swapSrc 4 1) (chunk8 1) = true := by heavy_decide
theorem sw1_src2 : SrcIs sw1.S0 864 864 (swapSrc 4 1) (chunk8 2) = true := by heavy_decide
theorem sw1_src3 : SrcIs sw1.S0 864 864 (swapSrc 4 1) (chunk8 3) = true := by heavy_decide
theorem sw1_src4 : SrcIs sw1.S0 864 864 (swapSrc 4 1) (chunk8 4) = true := by heavy_decide
theorem sw1_src5 : SrcIs sw1.S0 864 864 (swapSrc 4 1) (chunk8 5) = true := by heavy_decide
theorem sw1_src6 : SrcIs sw1.S0 864 864 (swapSrc 4 1) (chunk8 6) = true := by heavy_decide
theorem sw1_src7 : SrcIs sw1.S0 864 864 (swapSrc 4 1) (chunk8 7) = true := by heavy_decide

theorem sw1_src : ∀ i < 8, SrcIs sw1.S0 864 864 (swapSrc 4 1) (chunk8 i) = true :=
  chunks_of sw1_src0 sw1_src1 sw1_src2 sw1_src3 sw1_src4 sw1_src5 sw1_src6 sw1_src7

theorem sw1_keeps : Keeps sw1.S0 sKeep = true := by heavy_decide

end

end ProverAsm.Witness.X64.Tramp.Fc
