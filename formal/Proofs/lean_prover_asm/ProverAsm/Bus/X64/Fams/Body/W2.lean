module

public import ProverAsm.Bus.X64.Fams.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: a row's fold, walk 2, from `c248` to `c271` -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk wB2 := run code jumpTargets cuts c248.i c248.S

public section

theorem eB2 : edgeOk2 (σAt wB2.S0 c271 200) c248 c271 17 wB2.S0 [(7, 0, 712)] = true := by heavy_decide

theorem fB2 : factsOk FX (σAt wB2.S0 c271 200) F248 F271 (fun _ _ _ => []) = true := by heavy_decide

/-- The edge sets no ghost below `100` and its writes are `c271`'s dirty ranges. -/
theorem kB2 : ((List.range 100).all fun j => (σAt wB2.S0 c271 200).lookup j == none) &&
    (c248.dirty ++ [(7, 0, 712)]).all (covered (σAt wB2.S0 c271 200) [] c248 c271) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
