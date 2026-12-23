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
# `gkr::prove_products_with`: `Q`'s walks, the pairs' loop of tree 0's odd tail, its first half (through `gcut`s)

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk_shared wkP0_0 := run code jumpTargets (stops ++ [4216]) (tp 0).i (tp 0).S
@[expose] public section

def rkP0_0 : Option (List Leaf) := run code jumpTargets (stops ++ [4216]) (tp 0).i (tp 0).S

end

@[expose] public section

def gcP0_0 : Cut2 := gcut (tp 0) (leafAt rkP0_0 5) 4216 700

end

sym_walk_shared wkP0_1 := run code jumpTargets (stops ++ [4256]) gcP0_0.i gcP0_0.S
@[expose] public section

def rkP0_1 : Option (List Leaf) := run code jumpTargets (stops ++ [4256]) gcP0_0.i gcP0_0.S

end

@[expose] public section

def gcP0_1 : Cut2 := gcut gcP0_0 (leafAt rkP0_1 0) 4256 800

end

sym_walk_shared wkP0_2 := run code jumpTargets (stops ++ [4296]) gcP0_1.i gcP0_1.S
@[expose] public section

def rkP0_2 : Option (List Leaf) := run code jumpTargets (stops ++ [4296]) gcP0_1.i gcP0_1.S

end

@[expose] public section

def gcP0_2 : Cut2 := gcut gcP0_1 (leafAt rkP0_2 0) 4296 700

end

sym_walk_shared wkP0_3 := run code jumpTargets (stops ++ [4326]) gcP0_2.i gcP0_2.S
@[expose] public section

def rkP0_3 : Option (List Leaf) := run code jumpTargets (stops ++ [4326]) gcP0_2.i gcP0_2.S

end

@[expose] public section

def gcP0_3 : Cut2 := gcut gcP0_2 (leafAt rkP0_3 0) 4326 800

end

sym_walk_shared wkP0_4 := run code jumpTargets (stops ++ [4356]) gcP0_3.i gcP0_3.S
@[expose] public section

def rkP0_4 : Option (List Leaf) := run code jumpTargets (stops ++ [4356]) gcP0_3.i gcP0_3.S

end

@[expose] public section

def gcP0_4 : Cut2 := gcut gcP0_3 (leafAt rkP0_4 0) 4356 700

end

sym_walk_shared wkP0_5 := run code jumpTargets (stops ++ [4386]) gcP0_4.i gcP0_4.S
@[expose] public section

def rkP0_5 : Option (List Leaf) := run code jumpTargets (stops ++ [4386]) gcP0_4.i gcP0_4.S

end

@[expose] public section

def gcP0_5 : Cut2 := gcut gcP0_4 (leafAt rkP0_5 0) 4386 800

end


public section

theorem okP0_0_5 :
    edgeOk2 (srcσ (leafAt rkP0_0 5) [(700, (.reg .rax)), (701, (.vl .mm0 0)), (702, (.vl .mm0 1)), (703, (.vl .mm0 2)), (704, (.vl .mm0 3)), (705, (.vl .mm2 0)), (706, (.vl .mm2 1)), (707, (.vl .mm2 2)), (708, (.vl .mm2 3)), (709, (.vl .mm1 0)), (710, (.vl .mm1 1)), (711, (.vl .mm1 2)), (712, (.vl .mm1 3)), (713, (.vl .mm3 0)), (714, (.vl .mm3 1)), (715, (.vl .mm3 2)), (716, (.vl .mm3 3)), (717, (.vl .mm8 0)), (718, (.vl .mm8 1)), (719, (.vl .mm8 2)), (720, (.vl .mm8 3)), (721, (.vl .mm7 0)), (722, (.vl .mm7 1)), (723, (.vl .mm7 2)), (724, (.vl .mm7 3)), (725, (.vl .mm6 0)), (726, (.vl .mm6 1)), (727, (.vl .mm6 2)), (728, (.vl .mm6 3)), (729, (.vl .mm5 0)), (730, (.vl .mm5 2)), (731, (.vl .mm4 0)), (732, (.vl .mm4 2))]) (tp 0) gcP0_0 28 (leafAt rkP0_0 5)
      [(8, 32, 1472)] = true := by
  heavy_decide

theorem okP0_1_0 :
    edgeOk2 (srcσ (leafAt rkP0_1 0) [(800, (.reg .rax)), (801, (.vl .mm4 0)), (802, (.vl .mm4 1)), (803, (.vl .mm4 2)), (804, (.vl .mm4 3)), (805, (.vl .mm3 0)), (806, (.vl .mm3 1)), (807, (.vl .mm3 2)), (808, (.vl .mm3 3)), (809, (.vl .mm6 0)), (810, (.vl .mm6 2)), (811, (.vl .mm5 0)), (812, (.vl .mm5 1)), (813, (.vl .mm5 2)), (814, (.vl .mm5 3)), (815, (.vl .mm2 0)), (816, (.vl .mm2 1)), (817, (.vl .mm2 2)), (818, (.vl .mm2 3)), (819, (.vl .mm9 0)), (820, (.vl .mm9 1)), (821, (.vl .mm9 2)), (822, (.vl .mm9 3)), (823, (.vl .mm8 0)), (824, (.vl .mm8 2)), (825, (.vl .mm7 0)), (826, (.vl .mm7 1)), (827, (.vl .mm7 2)), (828, (.vl .mm7 3)), (829, (.vl .mm1 0)), (830, (.vl .mm1 1)), (831, (.vl .mm1 2)), (832, (.vl .mm1 3)), (833, (.vl .mm0 0)), (834, (.vl .mm0 1)), (835, (.vl .mm0 2)), (836, (.vl .mm0 3))]) gcP0_0 gcP0_1 28 (leafAt rkP0_1 0)
      [] = true := by
  heavy_decide

theorem okP0_2_0 :
    edgeOk2 (srcσ (leafAt rkP0_2 0) [(700, (.reg .rax)), (701, (.reg .rdi)), (702, (.vl .mm2 0)), (703, (.vl .mm2 1)), (704, (.vl .mm9 0)), (705, (.vl .mm9 1)), (706, (.vl .mm9 2)), (707, (.vl .mm9 3)), (708, (.vl .mm4 0)), (709, (.vl .mm4 1)), (710, (.vl .mm4 2)), (711, (.vl .mm4 3)), (712, (.vl .mm8 0)), (713, (.vl .mm8 2)), (714, (.vl .mm7 0)), (715, (.vl .mm7 1)), (716, (.vl .mm7 2)), (717, (.vl .mm7 3)), (718, (.vl .mm6 0)), (719, (.vl .mm6 2)), (720, (.vl .mm5 0)), (721, (.vl .mm5 1)), (722, (.vl .mm5 2)), (723, (.vl .mm5 3)), (724, (.vl .mm3 0)), (725, (.vl .mm3 2)), (726, (.vl .mm11 0)), (727, (.vl .mm11 1)), (728, (.vl .mm11 2)), (729, (.vl .mm11 3)), (730, (.vl .mm10 0)), (731, (.vl .mm10 1)), (732, (.vl .mm10 2)), (733, (.vl .mm10 3)), (734, (.vl .mm1 0)), (735, (.vl .mm1 1)), (736, (.vl .mm1 2)), (737, (.vl .mm1 3)), (738, (.vl .mm0 0)), (739, (.vl .mm0 1)), (740, (.vl .mm0 2)), (741, (.vl .mm0 3))]) gcP0_1 gcP0_2 28 (leafAt rkP0_2 0)
      [] = true := by
  heavy_decide

theorem okP0_3_0 :
    edgeOk2 (srcσ (leafAt rkP0_3 0) [(800, (.reg .rax)), (801, (.reg .rdi)), (802, (.vl .mm1 0)), (803, (.vl .mm1 1)), (804, (.vl .mm1 2)), (805, (.vl .mm1 3)), (806, (.vl .mm5 0)), (807, (.vl .mm5 1)), (808, (.vl .mm5 2)), (809, (.vl .mm5 3)), (810, (.vl .mm3 0)), (811, (.vl .mm3 1)), (812, (.vl .mm3 2)), (813, (.vl .mm3 3)), (814, (.vl .mm14 0)), (815, (.vl .mm14 1)), (816, (.vl .mm14 2)), (817, (.vl .mm14 3)), (818, (.vl .mm0 0)), (819, (.vl .mm0 1)), (820, (.vl .mm0 2)), (821, (.vl .mm0 3)), (822, (.vl .mm6 0)), (823, (.vl .mm6 2)), (824, (.vl .mm2 0)), (825, (.vl .mm2 1)), (826, (.vl .mm2 2)), (827, (.vl .mm2 3)), (828, (.vl .mm4 0)), (829, (.vl .mm4 1)), (830, (.vl .mm4 2)), (831, (.vl .mm4 3)), (832, (.vl .mm9 0)), (833, (.vl .mm9 1)), (834, (.vl .mm9 2)), (835, (.vl .mm9 3)), (836, (.vl .mm8 0)), (837, (.vl .mm8 2)), (838, (.vl .mm7 0)), (839, (.vl .mm7 1)), (840, (.vl .mm7 2)), (841, (.vl .mm7 3)), (842, (.vl .mm11 0)), (843, (.vl .mm11 1)), (844, (.vl .mm11 2)), (845, (.vl .mm11 3)), (846, (.vl .mm10 0)), (847, (.vl .mm10 1)), (848, (.vl .mm10 2)), (849, (.vl .mm10 3))]) gcP0_2 gcP0_3 28 (leafAt rkP0_3 0)
      [] = true := by
  heavy_decide

theorem okP0_4_0 :
    edgeOk2 (srcσ (leafAt rkP0_4 0) [(700, (.reg .rax)), (701, (.reg .rcx)), (702, (.reg .rdi)), (703, (.vl .mm2 0)), (704, (.vl .mm2 1)), (705, (.vl .mm2 2)), (706, (.vl .mm2 3)), (707, (.vl .mm1 0)), (708, (.vl .mm1 1)), (709, (.vl .mm3 0)), (710, (.vl .mm3 1)), (711, (.vl .mm0 0)), (712, (.vl .mm0 1)), (713, (.vl .mm5 0)), (714, (.vl .mm5 1)), (715, (.vl .mm4 0)), (716, (.vl .mm4 1)), (717, (.vl .mm15 0)), (718, (.vl .mm15 1)), (719, (.vl .mm15 2)), (720, (.vl .mm15 3)), (721, (.vl .mm14 0)), (722, (.vl .mm14 1)), (723, (.vl .mm14 2)), (724, (.vl .mm14 3)), (725, (.vl .mm9 0)), (726, (.vl .mm9 1)), (727, (.vl .mm9 2)), (728, (.vl .mm9 3)), (729, (.vl .mm8 0)), (730, (.vl .mm8 2)), (731, (.vl .mm7 0)), (732, (.vl .mm7 1)), (733, (.vl .mm7 2)), (734, (.vl .mm7 3)), (735, (.vl .mm11 0)), (736, (.vl .mm11 1)), (737, (.vl .mm11 2)), (738, (.vl .mm11 3)), (739, (.vl .mm10 0)), (740, (.vl .mm10 1)), (741, (.vl .mm10 2)), (742, (.vl .mm10 3))]) gcP0_3 gcP0_4 28 (leafAt rkP0_4 0)
      [] = true := by
  heavy_decide

theorem okP0_5_0 :
    edgeOk2 (srcσ (leafAt rkP0_5 0) [(800, (.reg .rax)), (801, (.reg .rcx)), (802, (.reg .rdi)), (803, (.vl .mm6 0)), (804, (.vl .mm6 1)), (805, (.vl .mm6 2)), (806, (.vl .mm6 3)), (807, (.vl .mm0 0)), (808, (.vl .mm0 1)), (809, (.vl .mm1 0)), (810, (.vl .mm1 1)), (811, (.vl .mm1 2)), (812, (.vl .mm1 3)), (813, (.vl .mm3 0)), (814, (.vl .mm3 1)), (815, (.vl .mm3 2)), (816, (.vl .mm3 3)), (817, (.vl .mm2 0)), (818, (.vl .mm2 1)), (819, (.vl .mm2 2)), (820, (.vl .mm2 3)), (821, (.vl .mm4 0)), (822, (.vl .mm4 1)), (823, (.vl .mm4 2)), (824, (.vl .mm4 3)), (825, (.vl .mm5 0)), (826, (.vl .mm5 1)), (827, (.vl .mm5 2)), (828, (.vl .mm5 3)), (829, (.vl .mm15 0)), (830, (.vl .mm15 1)), (831, (.vl .mm15 2)), (832, (.vl .mm15 3)), (833, (.vl .mm14 0)), (834, (.vl .mm14 1)), (835, (.vl .mm14 2)), (836, (.vl .mm14 3)), (837, (.vl .mm9 0)), (838, (.vl .mm9 1)), (839, (.vl .mm9 2)), (840, (.vl .mm9 3)), (841, (.vl .mm8 0)), (842, (.vl .mm8 2)), (843, (.vl .mm7 0)), (844, (.vl .mm7 1)), (845, (.vl .mm7 2)), (846, (.vl .mm7 3)), (847, (.vl .mm11 0)), (848, (.vl .mm11 1)), (849, (.vl .mm11 2)), (850, (.vl .mm11 3)), (851, (.vl .mm10 0)), (852, (.vl .mm10 1)), (853, (.vl .mm10 2)), (854, (.vl .mm10 3))]) gcP0_4 gcP0_5 28 (leafAt rkP0_5 0)
      [] = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.Q
