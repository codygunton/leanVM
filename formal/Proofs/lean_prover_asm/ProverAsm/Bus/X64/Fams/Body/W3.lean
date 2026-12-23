module

public import ProverAsm.Bus.X64.Fams.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: a row's fold, walk 3, from `c271` to `c296` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk wB3 := run code jumpTargets cuts c271.i c271.S

public section

theorem eB3 : edgeOk2 (σAt wB3.S0 c296 300) c271 c296 17 wB3.S0 [(7, 0, 712)] = true := by heavy_decide

theorem fB3 : factsOk FX (σAt wB3.S0 c296 300) F271 F296 (fun _ _ _ => []) = true := by heavy_decide

/-- The edge sets no ghost below `100` and its writes are `c296`'s dirty ranges. -/
theorem kB3 : ((List.range 100).all fun j => (σAt wB3.S0 c296 300).lookup j == none) &&
    (c271.dirty ++ [(7, 0, 712)]).all (covered (σAt wB3.S0 c296 300) [] c271 c296) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
