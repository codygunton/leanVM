module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
public meta import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
import ProverAsm.Heavy

/-!
# The slice's swap loop for `j = 4` (`405 → 435`)

In a module of its own, to bound the memory of its kernel checks
(`ProverAsm.Witness.X64.Tramp.Fc.SliceWalks`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk sw4 := run fcCode (jumpTable fcCode) [435] 405 (stageS fcT stRegs)

theorem sw4_next : NextOk fcT sw4.S0 stRegs [] 864 1376 = true := by heavy_decide

theorem sw4_src0 : SrcIs sw4.S0 864 864 (swapSrc 16 4) (chunk8 0) = true := by heavy_decide
theorem sw4_src1 : SrcIs sw4.S0 864 864 (swapSrc 16 4) (chunk8 1) = true := by heavy_decide
theorem sw4_src2 : SrcIs sw4.S0 864 864 (swapSrc 16 4) (chunk8 2) = true := by heavy_decide
theorem sw4_src3 : SrcIs sw4.S0 864 864 (swapSrc 16 4) (chunk8 3) = true := by heavy_decide
theorem sw4_src4 : SrcIs sw4.S0 864 864 (swapSrc 16 4) (chunk8 4) = true := by heavy_decide
theorem sw4_src5 : SrcIs sw4.S0 864 864 (swapSrc 16 4) (chunk8 5) = true := by heavy_decide
theorem sw4_src6 : SrcIs sw4.S0 864 864 (swapSrc 16 4) (chunk8 6) = true := by heavy_decide
theorem sw4_src7 : SrcIs sw4.S0 864 864 (swapSrc 16 4) (chunk8 7) = true := by heavy_decide

theorem sw4_src : ∀ i < 8, SrcIs sw4.S0 864 864 (swapSrc 16 4) (chunk8 i) = true :=
  chunks_of sw4_src0 sw4_src1 sw4_src2 sw4_src3 sw4_src4 sw4_src5 sw4_src6 sw4_src7

theorem sw4_keeps : Keeps sw4.S0 sKeep = true := by heavy_decide

end

end ProverAsm.Witness.X64.Tramp.Fc
