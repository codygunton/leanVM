module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
public meta import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
import ProverAsm.Heavy

/-!
# The slice's swap loop for `j = 8` (`394 → 405`)

In a module of its own, to bound the memory of its kernel checks
(`ProverAsm.Witness.X64.Tramp.Fc.SliceWalks`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk sw8 := run fcCode (jumpTable fcCode) [405] 394 (stageS fcT j8Regs j8Vregs)

theorem sw8_next : NextOk fcT sw8.S0 stRegs [] 864 1376 = true := by heavy_decide

theorem sw8_src0 : SrcIs sw8.S0 864 864 (swapSrc 32 8) (chunk8 0) = true := by heavy_decide
theorem sw8_src1 : SrcIs sw8.S0 864 864 (swapSrc 32 8) (chunk8 1) = true := by heavy_decide
theorem sw8_src2 : SrcIs sw8.S0 864 864 (swapSrc 32 8) (chunk8 2) = true := by heavy_decide
theorem sw8_src3 : SrcIs sw8.S0 864 864 (swapSrc 32 8) (chunk8 3) = true := by heavy_decide
theorem sw8_src4 : SrcIs sw8.S0 864 864 (swapSrc 32 8) (chunk8 4) = true := by heavy_decide
theorem sw8_src5 : SrcIs sw8.S0 864 864 (swapSrc 32 8) (chunk8 5) = true := by heavy_decide
theorem sw8_src6 : SrcIs sw8.S0 864 864 (swapSrc 32 8) (chunk8 6) = true := by heavy_decide
theorem sw8_src7 : SrcIs sw8.S0 864 864 (swapSrc 32 8) (chunk8 7) = true := by heavy_decide

theorem sw8_src : ∀ i < 8, SrcIs sw8.S0 864 864 (swapSrc 32 8) (chunk8 i) = true :=
  chunks_of sw8_src0 sw8_src1 sw8_src2 sw8_src3 sw8_src4 sw8_src5 sw8_src6 sw8_src7

theorem sw8_keeps : Keeps sw8.S0 sKeep = true := by heavy_decide

end

end ProverAsm.Witness.X64.Tramp.Fc
