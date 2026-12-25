module

public import ProverAsm.Bus.X64.Products.RL.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s walks, the batch's turns

The symbolic walks of `RL`'s cuts (`RL/Cuts.lean`), of the batch's turns `bt j` (`stopsA`), `sym_walk_shared`: each turn's products share their subterms.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk_shared wBt0 := run code jumpTargets stopsA (bt 0).i (bt 0).S
sym_walk_shared wBt1 := run code jumpTargets stopsA (bt 1).i (bt 1).S
sym_walk_shared wBt2 := run code jumpTargets stopsA (bt 2).i (bt 2).S
sym_walk_shared wBt3 := run code jumpTargets stopsA (bt 3).i (bt 3).S

end

end ProverAsm.Bus.X64.Products.RL
