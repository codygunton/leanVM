module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks
public meta import ProverAsm.Witness.X64.Tramp.Fc.SliceWalks

/-!
# The slice's gather (`181 → 394`)

In a module of its own, to bound the memory of its kernel checks
(`ProverAsm.Witness.X64.Tramp.Fc.SliceWalks`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk swG := run fcCode (jumpTable fcCode) [394] 181 sgS

theorem swG_next : NextOk fcT swG.S0 j8Regs j8Vregs 96 1376 = true := by decide +kernel

theorem swG_src0 : GSrcIs swG.S0 (chunk8 0) = true := by decide +kernel
theorem swG_src1 : GSrcIs swG.S0 (chunk8 1) = true := by decide +kernel
theorem swG_src2 : GSrcIs swG.S0 (chunk8 2) = true := by decide +kernel
theorem swG_src3 : GSrcIs swG.S0 (chunk8 3) = true := by decide +kernel
theorem swG_src4 : GSrcIs swG.S0 (chunk8 4) = true := by decide +kernel
theorem swG_src5 : GSrcIs swG.S0 (chunk8 5) = true := by decide +kernel
theorem swG_src6 : GSrcIs swG.S0 (chunk8 6) = true := by decide +kernel
theorem swG_src7 : GSrcIs swG.S0 (chunk8 7) = true := by decide +kernel

theorem swG_src : ∀ i < 8, GSrcIs swG.S0 (chunk8 i) = true :=
  chunks_of swG_src0 swG_src1 swG_src2 swG_src3 swG_src4 swG_src5 swG_src6 swG_src7

theorem swG_regs : swG.S0.reg .rdx = some (.var 18) ∧
    swG.S0.reg .r8 = some (.bin .add .W64 (.var 19) (.lit 1)) ∧
    Keeps swG.S0 [.rax, .rbx, .rcx, .rsi, .rbp, .r10, .r14] = true ∧
    writesWithin swG.S0 sLim = true := by decide +kernel

end

end ProverAsm.Witness.X64.Tramp.Fc
