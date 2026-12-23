module

public import ProverAsm.Bus.X64.Fams.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: a row's fold, walk 1, from `fo` to `c248` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk wB1 := run code jumpTargets cuts fo.i fo.S

public section

theorem eB1 : edgeOk2 (σAt wB1.S0 c248 100) fo c248 17 wB1.S0 [(7, 0, 712)] = true := by heavy_decide

theorem fB1 : factsOk FX (σAt wB1.S0 c248 100) [] F248 (fun _ _ _ => []) = true := by heavy_decide

/-- The edge sets no ghost below `100` and its writes are `c248`'s dirty ranges. -/
theorem kB1 : ((List.range 100).all fun j => (σAt wB1.S0 c248 100).lookup j == none) &&
    (fo.dirty ++ [(7, 0, 712)]).all (covered (σAt wB1.S0 c248 100) [] fo c248) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
