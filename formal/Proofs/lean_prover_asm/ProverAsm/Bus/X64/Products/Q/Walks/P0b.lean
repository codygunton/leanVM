module

public import ProverAsm.Bus.X64.Products.Q.Walks.P0a
public import ProverAsm.Bus.X64.Products.RL.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Q.Walks.P0a
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `Q`'s walks, the pairs' loop of tree 0's odd tail, its second half (through `gcut`s)

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk_shared wkP0_6 := run code jumpTargets (stops ++ [4416]) gcP0_5.i gcP0_5.S
@[expose] public section

def rkP0_6 : Option (List Leaf) := run code jumpTargets (stops ++ [4416]) gcP0_5.i gcP0_5.S

end

@[expose] public section

def gcP0_6 : Cut2 := gcut gcP0_5 (leafAt rkP0_6 0) 4416 700

end

sym_walk_shared wkP0_7 := run code jumpTargets (stops ++ [4446]) gcP0_6.i gcP0_6.S
@[expose] public section

def rkP0_7 : Option (List Leaf) := run code jumpTargets (stops ++ [4446]) gcP0_6.i gcP0_6.S

end

@[expose] public section

def gcP0_7 : Cut2 := gcut gcP0_6 (leafAt rkP0_7 0) 4446 800

end

sym_walk_shared wkP0_8 := run code jumpTargets (stops ++ [4476]) gcP0_7.i gcP0_7.S
@[expose] public section

def rkP0_8 : Option (List Leaf) := run code jumpTargets (stops ++ [4476]) gcP0_7.i gcP0_7.S

end

@[expose] public section

def gcP0_8 : Cut2 := gcut gcP0_7 (leafAt rkP0_8 0) 4476 700

end

sym_walk_shared wkP0_9 := run code jumpTargets (stops ++ [4516]) gcP0_8.i gcP0_8.S
@[expose] public section

def rkP0_9 : Option (List Leaf) := run code jumpTargets (stops ++ [4516]) gcP0_8.i gcP0_8.S

end

@[expose] public section

def gcP0_9 : Cut2 := gcut gcP0_8 (leafAt rkP0_9 0) 4516 800

end

sym_walk_shared wkP0_10 := run code jumpTargets (stops ++ [4556]) gcP0_9.i gcP0_9.S
@[expose] public section

def rkP0_10 : Option (List Leaf) := run code jumpTargets (stops ++ [4556]) gcP0_9.i gcP0_9.S

end

@[expose] public section

def gcP0_10 : Cut2 := gcut gcP0_9 (leafAt rkP0_10 0) 4556 700

end

sym_walk_shared wkP0_11 := run code jumpTargets (stops ++ [4586]) gcP0_10.i gcP0_10.S
@[expose] public section

def rkP0_11 : Option (List Leaf) := run code jumpTargets (stops ++ [4586]) gcP0_10.i gcP0_10.S

end

@[expose] public section

def gcP0_11 : Cut2 := gcut gcP0_10 (leafAt rkP0_11 0) 4586 800

end

sym_walk_shared wkP0_12 := run code jumpTargets stops gcP0_11.i gcP0_11.S
@[expose] public section

def rkP0_12 : Option (List Leaf) := run code jumpTargets stops gcP0_11.i gcP0_11.S

end


public section

theorem okP0_6_0 :
    edgeOk2 (srcσ (leafAt rkP0_6 0) [(700, (.reg .rax)), (701, (.reg .rbx)), (702, (.reg .rcx)), (703, (.reg .rdx)), (704, (.reg .rsi)), (705, (.reg .rdi)), (706, (.reg .r12)), (707, (.vl .mm7 0)), (708, (.vl .mm2 0)), (709, (.vl .mm2 1)), (710, (.vl .mm3 0)), (711, (.vl .mm3 2)), (712, (.vl .mm8 0)), (713, (.vl .mm8 2)), (714, (.vl .mm1 0)), (715, (.vl .mm1 1)), (716, (.vl .mm6 0)), (717, (.vl .mm6 1)), (718, (.vl .mm0 0)), (719, (.vl .mm0 1)), (720, (.vl .mm4 0)), (721, (.vl .mm4 1)), (722, (.vl .mm4 2)), (723, (.vl .mm4 3)), (724, (.vl .mm5 0)), (725, (.vl .mm5 1)), (726, (.vl .mm5 2)), (727, (.vl .mm5 3)), (728, (.vl .mm15 0)), (729, (.vl .mm15 1)), (730, (.vl .mm15 2)), (731, (.vl .mm15 3)), (732, (.vl .mm14 0)), (733, (.vl .mm14 1)), (734, (.vl .mm14 2)), (735, (.vl .mm14 3)), (736, (.vl .mm9 0)), (737, (.vl .mm9 1)), (738, (.vl .mm9 2)), (739, (.vl .mm9 3)), (740, (.vl .mm11 0)), (741, (.vl .mm11 1)), (742, (.vl .mm11 2)), (743, (.vl .mm11 3)), (744, (.vl .mm10 0)), (745, (.vl .mm10 1)), (746, (.vl .mm10 2)), (747, (.vl .mm10 3)), (748, (.word 2232)), (749, (.word 2224)), (750, (.word 2216)), (751, (.word 2208)), (752, (.word 184)), (753, (.word 176)), (754, (.word 168)), (755, (.word 160)), (756, (.word 152)), (757, (.word 144)), (758, (.word 136)), (759, (.word 128))]) gcP0_5 gcP0_6 28 (leafAt rkP0_6 0)
      [(8, 128, 2240)] = true := by
  heavy_decide

theorem okP0_7_0 :
    edgeOk2 (srcσ (leafAt rkP0_7 0) [(800, (.reg .rax)), (801, (.reg .rbx)), (802, (.reg .rcx)), (803, (.reg .rdx)), (804, (.reg .rsi)), (805, (.reg .rdi)), (806, (.reg .r8)), (807, (.reg .r9)), (808, (.reg .r12)), (809, (.reg .r13)), (810, (.vl .mm15 0)), (811, (.vl .mm15 1)), (812, (.vl .mm15 2)), (813, (.vl .mm15 3)), (814, (.vl .mm3 0)), (815, (.vl .mm3 2)), (816, (.vl .mm11 0)), (817, (.vl .mm11 1)), (818, (.vl .mm11 2)), (819, (.vl .mm11 3)), (820, (.vl .mm8 0)), (821, (.vl .mm8 1)), (822, (.vl .mm8 2)), (823, (.vl .mm8 3)), (824, (.vl .mm13 0)), (825, (.vl .mm13 1)), (826, (.vl .mm13 2)), (827, (.vl .mm13 3)), (828, (.vl .mm12 0)), (829, (.vl .mm12 1)), (830, (.vl .mm12 2)), (831, (.vl .mm12 3)), (832, (.vl .mm4 0)), (833, (.vl .mm4 2)), (834, (.vl .mm5 0)), (835, (.vl .mm5 2)), (836, (.vl .mm9 0)), (837, (.vl .mm9 1)), (838, (.vl .mm7 0)), (839, (.vl .mm7 1)), (840, (.vl .mm2 0)), (841, (.vl .mm2 1)), (842, (.vl .mm1 0)), (843, (.vl .mm1 1)), (844, (.vl .mm6 0)), (845, (.vl .mm6 1)), (846, (.vl .mm0 0)), (847, (.vl .mm0 1)), (848, (.vl .mm14 0)), (849, (.vl .mm14 1)), (850, (.vl .mm14 2)), (851, (.vl .mm14 3)), (852, (.vl .mm10 0)), (853, (.vl .mm10 1)), (854, (.vl .mm10 2)), (855, (.vl .mm10 3)), (856, (.word 2232)), (857, (.word 2224)), (858, (.word 2216)), (859, (.word 2208)), (860, (.word 184)), (861, (.word 176)), (862, (.word 168)), (863, (.word 160)), (864, (.word 152)), (865, (.word 144)), (866, (.word 136)), (867, (.word 128))]) gcP0_6 gcP0_7 28 (leafAt rkP0_7 0)
      [] = true := by
  heavy_decide

theorem okP0_8_0 :
    edgeOk2 (srcσ (leafAt rkP0_8 0) [(700, (.reg .rax)), (701, (.reg .rbx)), (702, (.reg .rcx)), (703, (.reg .rdx)), (704, (.reg .rsi)), (705, (.reg .rdi)), (706, (.reg .r8)), (707, (.reg .r9)), (708, (.reg .r12)), (709, (.reg .r13)), (710, (.vl .mm8 0)), (711, (.vl .mm8 1)), (712, (.vl .mm11 0)), (713, (.vl .mm11 1)), (714, (.vl .mm6 0)), (715, (.vl .mm6 1)), (716, (.vl .mm3 0)), (717, (.vl .mm3 1)), (718, (.vl .mm13 0)), (719, (.vl .mm13 1)), (720, (.vl .mm12 0)), (721, (.vl .mm12 1)), (722, (.vl .mm9 0)), (723, (.vl .mm9 1)), (724, (.vl .mm10 1)), (725, (.vl .mm15 0)), (726, (.vl .mm15 1)), (727, (.vl .mm15 2)), (728, (.vl .mm15 3)), (729, (.vl .mm4 0)), (730, (.vl .mm4 1)), (731, (.vl .mm4 2)), (732, (.vl .mm4 3)), (733, (.vl .mm5 0)), (734, (.vl .mm5 1)), (735, (.vl .mm5 2)), (736, (.vl .mm5 3)), (737, (.vl .mm7 0)), (738, (.vl .mm7 1)), (739, (.vl .mm2 0)), (740, (.vl .mm2 1)), (741, (.vl .mm1 0)), (742, (.vl .mm1 1)), (743, (.vl .mm0 0)), (744, (.vl .mm0 1)), (745, (.vl .mm14 0)), (746, (.vl .mm14 1)), (747, (.vl .mm14 2)), (748, (.vl .mm14 3)), (749, (.word 2232)), (750, (.word 2224)), (751, (.word 2216)), (752, (.word 2208)), (753, (.word 184)), (754, (.word 176)), (755, (.word 168)), (756, (.word 160)), (757, (.word 152)), (758, (.word 144)), (759, (.word 136)), (760, (.word 128))]) gcP0_7 gcP0_8 28 (leafAt rkP0_8 0)
      [] = true := by
  heavy_decide

theorem okP0_9_0 :
    edgeOk2 (srcσ (leafAt rkP0_9 0) [(800, (.reg .rax)), (801, (.reg .rbx)), (802, (.reg .rcx)), (803, (.reg .rdx)), (804, (.reg .rsi)), (805, (.reg .rdi)), (806, (.reg .r8)), (807, (.reg .r9)), (808, (.reg .r12)), (809, (.reg .r13)), (810, (.vl .mm3 0)), (811, (.vl .mm3 1)), (812, (.vl .mm7 0)), (813, (.vl .mm7 1)), (814, (.vl .mm11 0)), (815, (.vl .mm11 1)), (816, (.vl .mm8 0)), (817, (.vl .mm8 1)), (818, (.vl .mm0 0)), (819, (.vl .mm0 1)), (820, (.vl .mm13 0)), (821, (.vl .mm13 1)), (822, (.vl .mm13 2)), (823, (.vl .mm13 3)), (824, (.vl .mm12 0)), (825, (.vl .mm12 1)), (826, (.vl .mm12 2)), (827, (.vl .mm12 3)), (828, (.vl .mm6 0)), (829, (.vl .mm6 1)), (830, (.vl .mm2 0)), (831, (.vl .mm2 1)), (832, (.vl .mm1 0)), (833, (.vl .mm1 1)), (834, (.vl .mm10 0)), (835, (.vl .mm10 1)), (836, (.vl .mm9 0)), (837, (.vl .mm9 1)), (838, (.vl .mm14 0)), (839, (.vl .mm14 1)), (840, (.vl .mm15 0)), (841, (.vl .mm15 1)), (842, (.vl .mm15 2)), (843, (.vl .mm15 3)), (844, (.vl .mm4 0)), (845, (.vl .mm4 1)), (846, (.vl .mm4 2)), (847, (.vl .mm4 3)), (848, (.vl .mm5 0)), (849, (.vl .mm5 1)), (850, (.vl .mm5 2)), (851, (.vl .mm5 3)), (852, (.word 96)), (853, (.word 104)), (854, (.word 2232)), (855, (.word 2224)), (856, (.word 2216)), (857, (.word 2208)), (858, (.word 184)), (859, (.word 176)), (860, (.word 168)), (861, (.word 160)), (862, (.word 152)), (863, (.word 144)), (864, (.word 136)), (865, (.word 128)), (866, (.word 616)), (867, (.word 608))]) gcP0_8 gcP0_9 28 (leafAt rkP0_9 0)
      [(8, 96, 624)] = true := by
  heavy_decide

theorem okP0_10_0 :
    edgeOk2 (srcσ (leafAt rkP0_10 0) [(700, (.reg .rax)), (701, (.reg .rbx)), (702, (.reg .rcx)), (703, (.reg .rdx)), (704, (.reg .rsi)), (705, (.reg .rdi)), (706, (.reg .r8)), (707, (.reg .r9)), (708, (.reg .r12)), (709, (.reg .r13)), (710, (.reg .r14)), (711, (.reg .r15)), (712, (.vl .mm3 0)), (713, (.vl .mm3 1)), (714, (.vl .mm12 0)), (715, (.vl .mm12 1)), (716, (.vl .mm4 0)), (717, (.vl .mm4 1)), (718, (.vl .mm11 0)), (719, (.vl .mm11 1)), (720, (.vl .mm9 0)), (721, (.vl .mm9 1)), (722, (.vl .mm13 0)), (723, (.vl .mm13 1)), (724, (.vl .mm13 2)), (725, (.vl .mm13 3)), (726, (.vl .mm14 0)), (727, (.vl .mm14 1)), (728, (.vl .mm5 0)), (729, (.vl .mm5 1)), (730, (.vl .mm7 0)), (731, (.vl .mm7 1)), (732, (.vl .mm8 0)), (733, (.vl .mm8 1)), (734, (.vl .mm0 0)), (735, (.vl .mm0 1)), (736, (.vl .mm6 0)), (737, (.vl .mm6 1)), (738, (.vl .mm2 0)), (739, (.vl .mm2 1)), (740, (.vl .mm1 0)), (741, (.vl .mm1 1)), (742, (.vl .mm10 0)), (743, (.vl .mm10 1)), (744, (.vl .mm15 0)), (745, (.vl .mm15 1)), (746, (.vl .mm15 2)), (747, (.vl .mm15 3)), (748, (.word 96)), (749, (.word 104)), (750, (.word 224)), (751, (.word 232)), (752, (.word 2232)), (753, (.word 2224)), (754, (.word 2216)), (755, (.word 2208)), (756, (.word 184)), (757, (.word 176)), (758, (.word 168)), (759, (.word 160)), (760, (.word 152)), (761, (.word 144)), (762, (.word 136)), (763, (.word 128)), (764, (.word 616)), (765, (.word 608))]) gcP0_9 gcP0_10 28 (leafAt rkP0_10 0)
      [(8, 224, 240)] = true := by
  heavy_decide

theorem okP0_11_0 :
    edgeOk2 (srcσ (leafAt rkP0_11 0) [(800, (.reg .rax)), (801, (.reg .rbx)), (802, (.reg .rcx)), (803, (.reg .rdx)), (804, (.reg .rsi)), (805, (.reg .rdi)), (806, (.reg .r8)), (807, (.reg .r9)), (808, (.reg .r12)), (809, (.reg .r13)), (810, (.reg .r14)), (811, (.reg .r15)), (812, (.vl .mm0 0)), (813, (.vl .mm0 1)), (814, (.vl .mm10 0)), (815, (.vl .mm10 1)), (816, (.vl .mm10 2)), (817, (.vl .mm10 3)), (818, (.vl .mm9 0)), (819, (.vl .mm9 1)), (820, (.vl .mm9 2)), (821, (.vl .mm9 3)), (822, (.vl .mm2 0)), (823, (.vl .mm2 1)), (824, (.vl .mm2 2)), (825, (.vl .mm2 3)), (826, (.vl .mm14 0)), (827, (.vl .mm14 1)), (828, (.vl .mm8 0)), (829, (.vl .mm8 1)), (830, (.vl .mm7 0)), (831, (.vl .mm7 1)), (832, (.vl .mm12 0)), (833, (.vl .mm12 1)), (834, (.vl .mm4 0)), (835, (.vl .mm4 1)), (836, (.vl .mm11 0)), (837, (.vl .mm11 1)), (838, (.vl .mm13 0)), (839, (.vl .mm13 1)), (840, (.vl .mm13 2)), (841, (.vl .mm13 3)), (842, (.vl .mm5 0)), (843, (.vl .mm5 1)), (844, (.vl .mm6 0)), (845, (.vl .mm6 1)), (846, (.vl .mm15 0)), (847, (.vl .mm15 1)), (848, (.vl .mm15 2)), (849, (.vl .mm15 3)), (850, (.word 96)), (851, (.word 104)), (852, (.word 224)), (853, (.word 232)), (854, (.word 2232)), (855, (.word 2224)), (856, (.word 2216)), (857, (.word 2208)), (858, (.word 184)), (859, (.word 176)), (860, (.word 168)), (861, (.word 160)), (862, (.word 152)), (863, (.word 144)), (864, (.word 136)), (865, (.word 128)), (866, (.word 616)), (867, (.word 608))]) gcP0_10 gcP0_11 28 (leafAt rkP0_11 0)
      [] = true := by
  heavy_decide

theorem okP0_12_0 :
    edgeOk2 (srcσ (leafAt rkP0_12 0) [(644, (.reg .rax)), (615, (.reg .rcx)), (616, (.reg .rdx)), (617, (.reg .rsi)), (618, (.reg .rdi)), (619, (.reg .r8)), (620, (.reg .r9)), (621, (.reg .r10)), (622, (.reg .r11)), (623, (.reg .r12)), (624, (.reg .r14)), (625, (.reg .r15)), (632, (.vl .mm14 0)), (633, (.vl .mm14 1)), (634, (.vl .mm7 0)), (635, (.vl .mm7 1)), (636, (.vl .mm8 0)), (637, (.vl .mm8 1)), (638, (.vl .mm12 0)), (639, (.vl .mm12 1)), (640, (.vl .mm9 0)), (641, (.vl .mm9 1)), (642, (.vl .mm9 2)), (643, (.vl .mm9 3)), (626, (.word 40)), (627, (.word 48)), (628, (.word 96)), (629, (.word 104)), (630, (.word 224)), (631, (.word 232))]) gcP0_11 (tp 0) 28 (leafAt rkP0_12 0)
      [(8, 40, 56)] = true := by
  heavy_decide

theorem okP0_12_2 :
    edgeOk2 (srcσ (leafAt rkP0_12 2) [(654, (.vl .mm9 0)), (655, (.vl .mm9 1)), (656, (.vl .mm9 2)), (657, (.vl .mm9 3)), (658, (.vl .mm10 0)), (659, (.vl .mm10 1)), (660, (.vl .mm10 2)), (661, (.vl .mm10 3)), (662, (.vl .mm4 0)), (663, (.vl .mm4 1)), (664, (.vl .mm8 0)), (665, (.vl .mm8 1)), (666, (.vl .mm12 0)), (667, (.vl .mm12 1)), (668, (.vl .mm11 0)), (669, (.vl .mm11 1)), (670, (.vl .mm14 0)), (671, (.vl .mm14 1)), (672, (.vl .mm7 0)), (673, (.vl .mm7 1)), (675, (.word 96)), (676, (.word 104)), (677, (.word 224)), (678, (.word 232)), (674, (.word 480)), (679, (.lit (.bin .add .W64 (.var 264) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.var 612) (.bin .and .W32 (.var 262) (.lit 63))) (.bin .mul .W64 (.bin .shr .W64 (.var 612) (.bin .and .W32 (.var 262) (.lit 63))) (.lit 2))) (.lit 8)))))]) gcP0_11 (th 0) 26 (leafAt rkP0_12 2)
      [(8, 40, 488)] = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.Q
