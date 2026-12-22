module

public import ProverAsm.Bus.X64.Products.Q.Cuts
public import ProverAsm.Bus.X64.Products.RL.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Q.Cuts
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `Q`'s walks, x

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkTa0_0 := run code jumpTargets stops (ta 0).i (ta 0).S
sym_walk wkTa0_1 := run code jumpTargets stops (tb 0).i (tb 0).S
sym_walk wkTa0_2 := run code jumpTargets stops (th 0).i (th 0).S
sym_walk wkTa0_3 := run code jumpTargets stops (tf 0).i (tf 0).S

public section

theorem okTa0_0_0 :
    edgeOk2 (srcσ wkTa0_0.S0 []) (ta 0) (tn 0) 25 wkTa0_0.S0
      [] = true := by
  heavy_decide

theorem okTa0_0_2 :
    edgeOk2 (srcσ wkTa0_0.S2 []) (ta 0) (tn 0) 25 wkTa0_0.S2
      [] = true := by
  heavy_decide

theorem okTa0_2_0 :
    edgeOk2 (srcσ wkTa0_2.S0 [(612, (.reg .rdx)), (600, (.vl .mm4 0)), (601, (.vl .mm4 1)), (602, (.vl .mm4 2)), (603, (.vl .mm4 3)), (604, (.vl .mm2 0)), (605, (.vl .mm2 1)), (606, (.vl .mm2 2)), (607, (.vl .mm2 3)), (608, (.vl .mm1 0)), (609, (.vl .mm1 1)), (610, (.vl .mm1 2)), (611, (.vl .mm1 3))]) (th 0) (tb 0) 25 wkTa0_2.S0
      [] = true := by
  heavy_decide

theorem okTa0_2_1 :
    edgeOk2 (srcσ wkTa0_2.S1 []) (th 0) (tn 0) 25 wkTa0_2.S1
      [(8, 1088, 1184)] = true := by
  heavy_decide

theorem okTa0_3_0 :
    edgeOk2 (srcσ wkTa0_3.S0 []) (tf 0) (tn 0) 25 wkTa0_3.S0
      [] = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.Q
