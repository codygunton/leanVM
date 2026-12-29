module

public import Elf.X64.Sym.Cfg.Got
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# Part of `Walks` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Args.Walks`:
`foldK`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.PredictionArgs

set_option Elab.async false

@[expose] public section

/-- `Fold`'s multiplier, `0x9e3779b97f4a7c15`. -/
def foldK : Sym := .lit 11400714819323198485

end

end ProverX64V3Clmul.Execute.SegRun.Args
