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
# `gkr::prove_products_with`: `Q`'s walks, the odd tail of tree 0 (`eq.sum` over one pair) but the pairs' loop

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
    edgeOk2 (srcσ wkTa0_0.S0 []) (ta 0) (tn 0) 26 wkTa0_0.S0
      [] = true := by
  heavy_decide

theorem okTa0_0_2 :
    edgeOk2 (srcσ wkTa0_0.S2 []) (ta 0) (tn 0) 26 wkTa0_0.S2
      [] = true := by
  heavy_decide

theorem okTa0_0_4 :
    edgeOk2 (srcσ wkTa0_0.S4 [(612, (.reg .rdx)), (600, (.vl .mm4 0)), (601, (.vl .mm4 1)), (602, (.lit (.lit 0))), (603, (.lit (.lit 0))), (604, (.vl .mm2 0)), (605, (.vl .mm2 1)), (606, (.lit (.lit 0))), (607, (.lit (.lit 0))), (608, (.vl .mm1 0)), (609, (.vl .mm1 1)), (610, (.lit (.lit 0))), (611, (.lit (.lit 0)))]) (ta 0) (tb 0) 26 wkTa0_0.S4
      [(8, 216, 432)] = true := by
  heavy_decide

theorem okTa0_1_1 :
    edgeOk2 (srcσ wkTa0_1.S0 [(654, (.vl .mm9 0)), (655, (.vl .mm9 1)), (656, (.lit (.lit 0))), (657, (.lit (.lit 0))), (658, (.vl .mm10 0)), (659, (.vl .mm10 1)), (660, (.lit (.lit 0))), (661, (.lit (.lit 0))), (662, (.vl .mm4 0)), (663, (.vl .mm4 1)), (664, (.vl .mm8 0)), (665, (.vl .mm8 1)), (666, (.vl .mm12 0)), (667, (.vl .mm12 1)), (668, (.vl .mm11 0)), (669, (.vl .mm11 1)), (670, (.vl .mm14 0)), (671, (.vl .mm14 1)), (672, (.vl .mm7 0)), (673, (.vl .mm7 1)), (613, (.word 296)), (675, (.word 96)), (676, (.word 104)), (677, (.word 224)), (678, (.word 232)), (674, (.word 480)), (679, (.lit (.bin .add .W64 (.var 264) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.var 612) (.bin .and .W32 (.var 262) (.lit 63))) (.bin .mul .W64 (.bin .shr .W64 (.var 612) (.bin .and .W32 (.var 262) (.lit 63))) (.lit 2))) (.lit 8)))))]) (tb 0) (th 0) 26 wkTa0_1.S0
      [(8, 96, 2560)] = true := by
  heavy_decide

theorem okTa0_1_2 :
    edgeOk2 (srcσ wkTa0_1.S1 [(644, (.reg .rax)), (615, (.reg .rcx)), (616, (.reg .rdx)), (617, (.reg .rsi)), (618, (.reg .rdi)), (619, (.reg .r8)), (620, (.reg .r9)), (621, (.reg .r10)), (622, (.reg .r11)), (623, (.reg .r12)), (624, (.reg .r14)), (625, (.reg .r15)), (632, (.vl .mm14 0)), (633, (.vl .mm14 1)), (634, (.vl .mm7 0)), (635, (.vl .mm7 1)), (636, (.vl .mm8 0)), (637, (.vl .mm8 1)), (638, (.vl .mm12 0)), (639, (.vl .mm12 1)), (640, (.vl .mm9 0)), (641, (.vl .mm9 1)), (642, (.lit (.lit 0))), (643, (.lit (.lit 0))), (613, (.word 296)), (626, (.word 40)), (627, (.word 48)), (628, (.word 96)), (629, (.word 104)), (630, (.word 224)), (631, (.word 232)), (652, (.lit (.bin .add .W64 (.var 249) (.bin .mul .W64 (.bin .add .W64 (.bin .and .W64 (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.bin .and .W32 (.var 262) (.lit 63)))) (.var 612)) (.bin .mul .W64 (.bin .and .W64 (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.bin .and .W32 (.var 262) (.lit 63)))) (.var 612)) (.lit 2))) (.lit 8))))), (653, (.lit (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.lit 88) (.var 219)) (.bin .shl .W64 (.bin .add .W64 (.var 612) (.bin .mul .W64 (.var 612) (.lit 2))) (.lit 6))) (.lit 88))))]) (tb 0) (tp 0) 26 wkTa0_1.S1
      [(8, 40, 2560)] = true := by
  heavy_decide

theorem okTa0_2_0 :
    edgeOk2 (srcσ wkTa0_2.S0 [(612, (.reg .rdx)), (600, (.vl .mm4 0)), (601, (.vl .mm4 1)), (602, (.vl .mm4 2)), (603, (.vl .mm4 3)), (604, (.vl .mm2 0)), (605, (.vl .mm2 1)), (606, (.vl .mm2 2)), (607, (.vl .mm2 3)), (608, (.vl .mm1 0)), (609, (.vl .mm1 1)), (610, (.vl .mm1 2)), (611, (.vl .mm1 3))]) (th 0) (tb 0) 26 wkTa0_2.S0
      [] = true := by
  heavy_decide

theorem okTa0_2_1 :
    edgeOk2 (srcσ wkTa0_2.S1 []) (th 0) (tn 0) 26 wkTa0_2.S1
      [(8, 1088, 1184)] = true := by
  heavy_decide

theorem okTa0_3_0 :
    edgeOk2 (srcσ wkTa0_3.S0 []) (tf 0) (tn 0) 26 wkTa0_3.S0
      [] = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.Q
