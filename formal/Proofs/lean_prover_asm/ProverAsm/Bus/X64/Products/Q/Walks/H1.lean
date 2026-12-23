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
# `gkr::prove_products_with`: `Q`'s walks, the end of tree 1's odd tail's block (`.LBB384_538`, through `gcut`s)

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk_shared wkH1_0 := run code jumpTargets (stops ++ [4720]) (th 1).i (th 1).S
@[expose] public section

def rkH1_0 : Option (List Leaf) := run code jumpTargets (stops ++ [4720]) (th 1).i (th 1).S

end

@[expose] public section

def gcH1_0 : Cut2 := gcut (th 1) (leafAt rkH1_0 0) 4720 700

end

sym_walk_shared wkH1_1 := run code jumpTargets (stops ++ [4745]) gcH1_0.i gcH1_0.S
@[expose] public section

def rkH1_1 : Option (List Leaf) := run code jumpTargets (stops ++ [4745]) gcH1_0.i gcH1_0.S

end

@[expose] public section

def gcH1_1 : Cut2 := gcut gcH1_0 (leafAt rkH1_1 0) 4745 800

end

sym_walk_shared wkH1_2 := run code jumpTargets (stops ++ [4770]) gcH1_1.i gcH1_1.S
@[expose] public section

def rkH1_2 : Option (List Leaf) := run code jumpTargets (stops ++ [4770]) gcH1_1.i gcH1_1.S

end

@[expose] public section

def gcH1_2 : Cut2 := gcut gcH1_1 (leafAt rkH1_2 0) 4770 700

end

sym_walk_shared wkH1_3 := run code jumpTargets (stops ++ [4790]) gcH1_2.i gcH1_2.S
@[expose] public section

def rkH1_3 : Option (List Leaf) := run code jumpTargets (stops ++ [4790]) gcH1_2.i gcH1_2.S

end

@[expose] public section

def gcH1_3 : Cut2 := gcut gcH1_2 (leafAt rkH1_3 0) 4790 800

end

sym_walk_shared wkH1_4 := run code jumpTargets (stops ++ [4805]) gcH1_3.i gcH1_3.S
@[expose] public section

def rkH1_4 : Option (List Leaf) := run code jumpTargets (stops ++ [4805]) gcH1_3.i gcH1_3.S

end

@[expose] public section

def gcH1_4 : Cut2 := gcut gcH1_3 (leafAt rkH1_4 0) 4805 700

end

sym_walk_shared wkH1_5 := run code jumpTargets stops gcH1_4.i gcH1_4.S
@[expose] public section

def rkH1_5 : Option (List Leaf) := run code jumpTargets stops gcH1_4.i gcH1_4.S

end


public section

theorem okH1_0_0 :
    edgeOk2 (srcσ (leafAt rkH1_0 0) [(700, (.reg .r9)), (701, (.reg .r10)), (702, (.reg .r11)), (703, (.reg .r12)), (704, (.reg .r14)), (705, (.reg .r15)), (706, (.vl .mm12 0)), (707, (.vl .mm12 1)), (708, (.vl .mm12 2)), (709, (.vl .mm12 3)), (710, (.vl .mm11 0)), (711, (.vl .mm11 1)), (712, (.vl .mm11 2)), (713, (.vl .mm11 3)), (714, (.vl .mm10 0)), (715, (.vl .mm10 1)), (716, (.vl .mm10 2)), (717, (.vl .mm10 3)), (718, (.vl .mm2 0)), (719, (.vl .mm2 1)), (720, (.vl .mm2 2)), (721, (.vl .mm1 0)), (722, (.vl .mm1 2)), (723, (.vl .mm6 0)), (724, (.vl .mm9 0)), (725, (.vl .mm9 2)), (726, (.vl .mm8 0)), (727, (.vl .mm8 2)), (728, (.vl .mm7 0)), (729, (.vl .mm7 2)), (730, (.vl .mm5 0)), (731, (.vl .mm5 2)), (732, (.vl .mm3 0)), (733, (.vl .mm3 1)), (734, (.vl .mm4 0)), (735, (.vl .mm4 1)), (736, (.vl .mm0 0)), (737, (.vl .mm0 1))]) (th 1) gcH1_0 27 (leafAt rkH1_0 0)
      [] = true := by
  heavy_decide

theorem okH1_1_0 :
    edgeOk2 (srcσ (leafAt rkH1_1 0) [(800, (.reg .r9)), (801, (.reg .r10)), (802, (.reg .r11)), (803, (.reg .r12)), (804, (.reg .r14)), (805, (.reg .r15)), (806, (.vl .mm1 0)), (807, (.vl .mm1 1)), (808, (.vl .mm1 2)), (809, (.vl .mm1 3)), (810, (.vl .mm2 0)), (811, (.vl .mm2 1)), (812, (.vl .mm2 2)), (813, (.vl .mm2 3)), (814, (.vl .mm12 0)), (815, (.vl .mm12 1)), (816, (.vl .mm12 2)), (817, (.vl .mm12 3)), (818, (.vl .mm11 0)), (819, (.vl .mm11 1)), (820, (.vl .mm11 2)), (821, (.vl .mm11 3)), (822, (.vl .mm10 0)), (823, (.vl .mm10 2)), (824, (.vl .mm9 0)), (825, (.vl .mm9 2)), (826, (.vl .mm14 0)), (827, (.vl .mm14 1)), (828, (.vl .mm14 2)), (829, (.vl .mm13 0)), (830, (.vl .mm13 1)), (831, (.vl .mm13 2)), (832, (.vl .mm13 3)), (833, (.vl .mm6 0)), (834, (.vl .mm6 2)), (835, (.vl .mm8 0)), (836, (.vl .mm8 2)), (837, (.vl .mm7 0)), (838, (.vl .mm7 2)), (839, (.vl .mm5 0)), (840, (.vl .mm5 2)), (841, (.vl .mm3 0)), (842, (.vl .mm3 1)), (843, (.vl .mm4 0)), (844, (.vl .mm4 1)), (845, (.vl .mm0 0)), (846, (.vl .mm0 1))]) gcH1_0 gcH1_1 27 (leafAt rkH1_1 0)
      [] = true := by
  heavy_decide

theorem okH1_2_0 :
    edgeOk2 (srcσ (leafAt rkH1_2 0) [(700, (.reg .r9)), (701, (.reg .r10)), (702, (.reg .r11)), (703, (.reg .r12)), (704, (.reg .r14)), (705, (.reg .r15)), (706, (.vl .mm0 0)), (707, (.vl .mm0 1)), (708, (.vl .mm0 2)), (709, (.vl .mm0 3)), (710, (.vl .mm8 0)), (711, (.vl .mm8 1)), (712, (.vl .mm8 2)), (713, (.vl .mm8 3)), (714, (.vl .mm7 0)), (715, (.vl .mm7 1)), (716, (.vl .mm7 2)), (717, (.vl .mm7 3)), (718, (.vl .mm6 0)), (719, (.vl .mm6 1)), (720, (.vl .mm6 2)), (721, (.vl .mm6 3)), (722, (.vl .mm5 0)), (723, (.vl .mm5 1)), (724, (.vl .mm5 2)), (725, (.vl .mm5 3)), (726, (.vl .mm3 0)), (727, (.vl .mm3 1)), (728, (.vl .mm3 2)), (729, (.vl .mm4 0)), (730, (.vl .mm4 1)), (731, (.vl .mm4 2)), (732, (.vl .mm4 3)), (733, (.vl .mm11 0)), (734, (.vl .mm11 2)), (735, (.vl .mm12 0)), (736, (.vl .mm12 1)), (737, (.vl .mm12 2)), (738, (.vl .mm12 3)), (739, (.vl .mm2 0)), (740, (.vl .mm2 1)), (741, (.vl .mm2 2)), (742, (.vl .mm2 3)), (743, (.vl .mm1 0)), (744, (.vl .mm1 1)), (745, (.vl .mm1 2)), (746, (.vl .mm1 3)), (747, (.vl .mm10 0)), (748, (.vl .mm10 2)), (749, (.vl .mm9 0)), (750, (.vl .mm9 2)), (751, (.vl .mm14 0)), (752, (.vl .mm14 1)), (753, (.vl .mm14 2)), (754, (.vl .mm13 0)), (755, (.vl .mm13 1)), (756, (.vl .mm13 2)), (757, (.vl .mm13 3))]) gcH1_1 gcH1_2 27 (leafAt rkH1_2 0)
      [] = true := by
  heavy_decide

theorem okH1_3_0 :
    edgeOk2 (srcσ (leafAt rkH1_3 0) [(800, (.reg .r9)), (801, (.reg .r10)), (802, (.reg .r11)), (803, (.reg .r12)), (804, (.reg .r14)), (805, (.reg .r15)), (806, (.vl .mm3 0)), (807, (.vl .mm3 1)), (808, (.vl .mm3 2)), (809, (.vl .mm3 3)), (810, (.vl .mm5 0)), (811, (.vl .mm5 1)), (812, (.vl .mm5 2)), (813, (.vl .mm5 3)), (814, (.vl .mm0 0)), (815, (.vl .mm0 1)), (816, (.vl .mm0 2)), (817, (.vl .mm0 3)), (818, (.vl .mm4 0)), (819, (.vl .mm4 1)), (820, (.vl .mm4 2)), (821, (.vl .mm4 3)), (822, (.vl .mm8 0)), (823, (.vl .mm8 1)), (824, (.vl .mm8 2)), (825, (.vl .mm8 3)), (826, (.vl .mm7 0)), (827, (.vl .mm7 1)), (828, (.vl .mm7 2)), (829, (.vl .mm7 3)), (830, (.vl .mm6 0)), (831, (.vl .mm6 1)), (832, (.vl .mm6 2)), (833, (.vl .mm6 3)), (834, (.vl .mm11 0)), (835, (.vl .mm11 2)), (836, (.vl .mm12 0)), (837, (.vl .mm12 1)), (838, (.vl .mm12 2)), (839, (.vl .mm12 3)), (840, (.vl .mm2 0)), (841, (.vl .mm2 1)), (842, (.vl .mm2 2)), (843, (.vl .mm2 3)), (844, (.vl .mm1 0)), (845, (.vl .mm1 1)), (846, (.vl .mm1 2)), (847, (.vl .mm1 3)), (848, (.vl .mm10 0)), (849, (.vl .mm10 2)), (850, (.vl .mm9 0)), (851, (.vl .mm9 2)), (852, (.vl .mm14 0)), (853, (.vl .mm14 1)), (854, (.vl .mm14 2)), (855, (.vl .mm13 0)), (856, (.vl .mm13 1)), (857, (.vl .mm13 2)), (858, (.vl .mm13 3))]) gcH1_2 gcH1_3 27 (leafAt rkH1_3 0)
      [] = true := by
  heavy_decide

theorem okH1_4_0 :
    edgeOk2 (srcσ (leafAt rkH1_4 0) [(700, (.reg .r9)), (701, (.reg .r10)), (702, (.reg .r11)), (703, (.reg .r12)), (704, (.reg .r14)), (705, (.reg .r15)), (706, (.vl .mm2 0)), (707, (.vl .mm2 1)), (708, (.vl .mm2 2)), (709, (.vl .mm2 3)), (710, (.vl .mm1 0)), (711, (.vl .mm1 1)), (712, (.vl .mm1 2)), (713, (.vl .mm1 3)), (714, (.vl .mm4 0)), (715, (.vl .mm4 1)), (716, (.vl .mm4 2)), (717, (.vl .mm4 3)), (718, (.vl .mm3 0)), (719, (.vl .mm3 1)), (720, (.vl .mm3 2)), (721, (.vl .mm3 3)), (722, (.vl .mm0 0)), (723, (.vl .mm0 1)), (724, (.vl .mm0 2)), (725, (.vl .mm0 3)), (726, (.vl .mm8 0)), (727, (.vl .mm8 1)), (728, (.vl .mm8 2)), (729, (.vl .mm8 3)), (730, (.vl .mm7 0)), (731, (.vl .mm7 1)), (732, (.vl .mm7 2)), (733, (.vl .mm7 3)), (734, (.vl .mm6 0)), (735, (.vl .mm6 1)), (736, (.vl .mm6 2)), (737, (.vl .mm6 3)), (738, (.vl .mm11 0)), (739, (.vl .mm11 2)), (740, (.vl .mm12 0)), (741, (.vl .mm12 1)), (742, (.vl .mm12 2)), (743, (.vl .mm12 3)), (744, (.vl .mm10 0)), (745, (.vl .mm10 2)), (746, (.vl .mm9 0)), (747, (.vl .mm9 2)), (748, (.vl .mm14 0)), (749, (.vl .mm14 1)), (750, (.vl .mm14 2)), (751, (.vl .mm13 0)), (752, (.vl .mm13 1)), (753, (.vl .mm13 2)), (754, (.vl .mm13 3))]) gcH1_3 gcH1_4 27 (leafAt rkH1_4 0)
      [] = true := by
  heavy_decide

theorem okH1_5_0 :
    edgeOk2 (srcσ (leafAt rkH1_5 0) [(612, (.reg .rdx)), (600, (.vl .mm4 0)), (601, (.vl .mm4 1)), (602, (.vl .mm4 2)), (603, (.vl .mm4 3)), (604, (.vl .mm2 0)), (605, (.vl .mm2 1)), (606, (.vl .mm2 2)), (607, (.vl .mm2 3)), (608, (.vl .mm1 0)), (609, (.vl .mm1 1)), (610, (.vl .mm1 2)), (611, (.vl .mm1 3))]) gcH1_4 (tb 1) 26 (leafAt rkH1_5 0)
      [] = true := by
  heavy_decide

theorem okH1_5_1 :
    edgeOk2 (srcσ (leafAt rkH1_5 1) []) gcH1_4 (tn 1) 26 (leafAt rkH1_5 1)
      [(8, 1088, 1184)] = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.Q
