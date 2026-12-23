module

public import ProverAsm.Bus.X64.Fams.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: a row's fold, walk 4, from `c296` to `c323` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk wB4 := run code jumpTargets cuts c296.i c296.S

public section

theorem eB4 : edgeOk2 (σAt wB4.S0 c323 400) c296 c323 17 wB4.S0 [(7, 0, 712)] = true := by heavy_decide

theorem fB4 : factsOk FX (σAt wB4.S0 c323 400) F296 F323 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
