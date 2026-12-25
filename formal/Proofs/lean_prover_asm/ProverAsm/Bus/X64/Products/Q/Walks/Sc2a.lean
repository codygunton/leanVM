module

public import ProverAsm.Bus.X64.Products.Q.Cuts
public import ProverAsm.Bus.X64.Products.Q.EdgeQ
public import ProverAsm.Bus.X64.Products.RL.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Div
public meta import ProverAsm.Bus.X64.Products.Q.Cuts
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `Q`'s walks (part 1 of 3, walks 0 to 18), `round_message_scalar` of tree 2 and its dispatch

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkSc2_0 := run code jumpTargets stops (sc 2 3283).i (sc 2 3283).S
sym_walk wkSc2_0_d2 := run code jumpTargets stops 3344 (afterDiv 691 692 wkSc2_0.S2)
sym_walk wkSc2_0_d2_0 := run code jumpTargets stops 3418 (afterDiv 693 694 wkSc2_0_d2.S0)
sym_walk wkSc2_0_d2_1 := run code jumpTargets stops 3373 (afterDiv 693 694 wkSc2_0_d2.S1)
sym_walk wkSc2_0_d3 := run code jumpTargets stops 3298 (afterDiv 691 692 wkSc2_0.S3)
sym_walk wkSc2_0_d3_0 := run code jumpTargets stops 3418 (afterDiv 693 694 wkSc2_0_d3.S0)
sym_walk wkSc2_0_d3_1 := run code jumpTargets stops 3373 (afterDiv 693 694 wkSc2_0_d3.S1)
sym_walk wkSc2_1 := run code jumpTargets stops (sc 2 4890).i (sc 2 4890).S
sym_walk wkSc2_1_d1 := run code jumpTargets stops 3344 (afterDiv 691 692 wkSc2_1.S1)
sym_walk wkSc2_1_d1_0 := run code jumpTargets stops 3418 (afterDiv 693 694 wkSc2_1_d1.S0)
sym_walk wkSc2_1_d1_1 := run code jumpTargets stops 3373 (afterDiv 693 694 wkSc2_1_d1.S1)
sym_walk wkSc2_1_d2 := run code jumpTargets stops 3298 (afterDiv 691 692 wkSc2_1.S2)
sym_walk wkSc2_1_d2_0 := run code jumpTargets stops 3418 (afterDiv 693 694 wkSc2_1_d2.S0)
sym_walk wkSc2_1_d2_1 := run code jumpTargets stops 3373 (afterDiv 693 694 wkSc2_1_d2.S1)
sym_walk wkSc2_2 := run code jumpTargets (stops ++ calls) (sp 2).i (sp 2).S
@[expose] public section

def snSc2_2_0 : Cut2 := snap (sp 2) wkSc2_2.S0 4896

end

sym_walk wkSc2_2_0 := run code jumpTargets stops snSc2_2_0.i snSc2_2_0.S
@[expose] public section

def snSc2_2_3 : Cut2 := snap (sp 2) wkSc2_2.S3 3409

end

sym_walk wkSc2_2_3 := run code jumpTargets stops snSc2_2_3.i snSc2_2_3.S
sym_walk wkSc2_3 := run code jumpTargets stops (sp' 2).i (sp' 2).S
sym_walk wkSc2_4 := run code jumpTargets stops (ss 2).i (ss 2).S
sym_walk wkSc2_5 := run code jumpTargets stops (sl 2 3438).i (sl 2 3438).S
sym_walk wkSc2_6 := run code jumpTargets stops (sl 2 3444).i (sl 2 3444).S
sym_walk wkSc2_7 := run code jumpTargets stops (spm 2).i (spm 2).S
sym_walk wkSc2_8 := run code jumpTargets stops (sd 2).zC.i (sd 2).zC.S
sym_walk wkSc2_9 := run code jumpTargets stops (sd 2).z4C.i (sd 2).z4C.S
sym_walk wkSc2_10 := run code jumpTargets stops (sd 2).z1C.i (sd 2).z1C.S
sym_walk wkSc2_11 := run code jumpTargets stops (sd 2).zjC.i (sd 2).zjC.S
sym_walk wkSc2_12 := run code jumpTargets (stops ++ calls) ((sdCs 2).getD 0 qs).i ((sdCs 2).getD 0 qs).S
@[expose] public section

def snSc2_12_1 : Cut2 := snap ((sdCs 2).getD 0 qs) wkSc2_12.S1 3964

end

sym_walk wkSc2_12_1 := run code jumpTargets stops snSc2_12_1.i snSc2_12_1.S
@[expose] public section

def snSc2_12_3 : Cut2 := snap ((sdCs 2).getD 0 qs) wkSc2_12.S3 3964

end

sym_walk wkSc2_12_3 := run code jumpTargets stops snSc2_12_3.i snSc2_12_3.S
@[expose] public section

def snSc2_12_4 : Cut2 := snap ((sdCs 2).getD 0 qs) wkSc2_12.S4 4927

end

sym_walk wkSc2_12_4 := run code jumpTargets stops snSc2_12_4.i snSc2_12_4.S
sym_walk wkSc2_13 := run code jumpTargets stops ((sdCs 2).getD 1 qs).i ((sdCs 2).getD 1 qs).S
sym_walk wkSc2_14 := run code jumpTargets stops ((sdCs 2).getD 2 qs).i ((sdCs 2).getD 2 qs).S
sym_walk wkSc2_15 := run code jumpTargets stops ((sdCs 2).getD 3 qs).i ((sdCs 2).getD 3 qs).S
sym_walk wkSc2_16 := run code jumpTargets stops ((sdCs 2).getD 4 qs).i ((sdCs 2).getD 4 qs).S
sym_walk wkSc2_17 := run code jumpTargets stops ((sdCs 2).getD 5 qs).i ((sdCs 2).getD 5 qs).S
sym_walk wkSc2_18 := run code jumpTargets stops ((sdCs 2).getD 6 qs).i ((sdCs 2).getD 6 qs).S
public section

theorem okCSc2_0_0 :
    callOk2 (srcσ wkSc2_0.S0 []) [] [] (sc 2 3283) (sc 2 4890) 26 wkSc2_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_0_d2_0_0 :
    edgeOk2 (srcσ wkSc2_0_d2_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 3283) (sp 2) 26 wkSc2_0_d2_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_0_d2_0_1 :
    edgeOk2 (srcσ wkSc2_0_d2_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 3283) (ss 2) 26 wkSc2_0_d2_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_0_d2_1_0 :
    edgeOk2 (srcσ wkSc2_0_d2_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 3283) (ss 2) 26 wkSc2_0_d2_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_0_d2_1_1 :
    edgeOk2 (srcσ wkSc2_0_d2_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 3283) (sp 2) 26 wkSc2_0_d2_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_0_d3_0_0 :
    edgeOk2 (srcσ wkSc2_0_d3_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 3283) (sp 2) 26 wkSc2_0_d3_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_0_d3_0_1 :
    edgeOk2 (srcσ wkSc2_0_d3_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 3283) (ss 2) 26 wkSc2_0_d3_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_0_d3_1_0 :
    edgeOk2 (srcσ wkSc2_0_d3_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 3283) (ss 2) 26 wkSc2_0_d3_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_0_d3_1_1 :
    edgeOk2 (srcσ wkSc2_0_d3_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 3283) (sp 2) 26 wkSc2_0_d3_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_1_d1_0_0 :
    edgeOk2 (srcσ wkSc2_1_d1_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 4890) (sp 2) 26 wkSc2_1_d1_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_1_d1_0_1 :
    edgeOk2 (srcσ wkSc2_1_d1_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 4890) (ss 2) 26 wkSc2_1_d1_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_1_d1_1_0 :
    edgeOk2 (srcσ wkSc2_1_d1_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 4890) (ss 2) 26 wkSc2_1_d1_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_1_d1_1_1 :
    edgeOk2 (srcσ wkSc2_1_d1_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 4890) (sp 2) 26 wkSc2_1_d1_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_1_d2_0_0 :
    edgeOk2 (srcσ wkSc2_1_d2_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 4890) (sp 2) 26 wkSc2_1_d2_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_1_d2_0_1 :
    edgeOk2 (srcσ wkSc2_1_d2_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 4890) (ss 2) 26 wkSc2_1_d2_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_1_d2_1_0 :
    edgeOk2 (srcσ wkSc2_1_d2_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 4890) (ss 2) 26 wkSc2_1_d2_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_1_d2_1_1 :
    edgeOk2 (srcσ wkSc2_1_d2_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 2 4890) (sp 2) 26 wkSc2_1_d2_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc2_2_0 :
    edgeOk2 (snapσ (sp 2) wkSc2_2.S0) (sp 2) snSc2_2_0 26 wkSc2_2.S0 [(8, 40, 1696)] = true := by
  decide +kernel

theorem okCSc2_2_0_0 :
    callOk2 (srcσ wkSc2_2_0.S0 []) [] [] snSc2_2_0 (sp' 2) 26 wkSc2_2_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_2_2 :
    edgeOk2 (srcσ wkSc2_2.S2 [(645, (.reg .r8)), (258, (.reg .rax)), (259, (.reg .r14)), (260, (.word 48)), (690, (.word 56)), (229, (.lit (.var 229)))]) (sp 2) (sd 2).zC 26 wkSc2_2.S2
      [(8, 40, 1696)] = true := by
  decide +kernel

theorem okSc2_2_3 :
    edgeOk2 (snapσ (sp 2) wkSc2_2.S3) (sp 2) snSc2_2_3 26 wkSc2_2.S3 [(8, 40, 1696)] = true := by
  decide +kernel

theorem okCSc2_2_3_0 :
    callOk2 (srcσ wkSc2_2_3.S0 [(259, (.reg .r14)), (260, (.lit (.var 907))), (258, (.lit (.bin .add .W64 (.var 906) (.var 907))))]) [(.rax, 251)] [(8, 1472, 645)] snSc2_2_3 (spm 2) 26 wkSc2_2_3.S0
      [(9, 0, 8)] [(8, 1472, 1480)] [] = true := by
  decide +kernel

theorem okSc2_3_1 :
    edgeOk2 (srcσ wkSc2_3.S1 [(645, (.reg .r8)), (258, (.reg .rax)), (259, (.reg .r14)), (260, (.word 48)), (690, (.word 56)), (229, (.lit (.var 229)))]) (sp' 2) (sd 2).zC 26 wkSc2_3.S1
      [(8, 48, 168)] = true := by
  decide +kernel

theorem okCSc2_3_2 :
    callOk2 (srcσ wkSc2_3.S2 [(259, (.reg .r14)), (260, (.lit (.load 21 0 8))), (258, (.lit (.bin .add .W64 (.load 21 8 8) (.load 21 0 8))))]) [(.rax, 251)] [(8, 1472, 645)] (sp' 2) (spm 2) 26 wkSc2_3.S2
      [(9, 0, 8), (8, 48, 1480)] [(8, 1472, 1480)] [] = true := by
  decide +kernel

theorem okSc2_4_0 :
    edgeOk2 (srcσ wkSc2_4.S0 []) (ss 2) (ta 2) 26 wkSc2_4.S0
      [(8, 1088, 2376)] = true := by
  decide +kernel

theorem okSc2_4_1 :
    edgeOk2 (srcσ wkSc2_4.S1 [(256, (.reg .r15))]) (ss 2) (sl 2 3438) 26 wkSc2_4.S1
      [(8, 1088, 2376)] = true := by
  decide +kernel

theorem okCSc2_5_0 :
    callOk2 (srcσ wkSc2_5.S0 []) [] [] (sl 2 3438) (sl 2 3444) 26 wkSc2_5.S0
      [(9, 0, 8)] [(8, 1472, 1568)] [] = true := by
  decide +kernel

theorem okSc2_6_0 :
    edgeOk2 (srcσ wkSc2_6.S0 [(256, (.reg .r15))]) (sl 2 3444) (sl 2 3438) 26 wkSc2_6.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okSc2_6_1 :
    edgeOk2 (srcσ wkSc2_6.S0 []) (sl 2 3444) (ta 2) 26 wkSc2_6.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okSc2_7_2 :
    edgeOk2 (srcσ wkSc2_7.S1 [(690, (.word 56)), (229, (.lit (.var 229)))]) (spm 2) (sd 2).zC 26 wkSc2_7.S1
      [(8, 56, 64)] = true := by
  decide +kernel

theorem okSc2_8_0 :
    edgeOk2 (srcσ wkSc2_8.S0 []) (sd 2).zC (sd 2).zjC 27 wkSc2_8.S0
      [] = true := by
  decide +kernel

theorem okSc2_8_1 :
    edgeOk2 (srcσ wkSc2_8.S1 [(646, (.reg .rcx)), (647, (.reg .rdx)), (648, (.reg .rax)), (649, (.lit (.bin .sub .W64 (.bin .add .W64 (.var 645) (.lit 384)) (.lit 384))))]) (sd 2).zC (sd 2).z4C 27 wkSc2_8.S1
      [] = true := by
  decide +kernel

theorem okSc2_8_2 :
    edgeOk2 (srcσ wkSc2_8.S2 [(650, (.reg .rcx)), (651, (.reg .rdx)), (648, (.reg .rax)), (649, (.lit (.bin .add .W64 (.var 645) (.lit 0))))]) (sd 2).zC (sd 2).z1C 27 wkSc2_8.S2
      [] = true := by
  decide +kernel

theorem okSc2_9_0 :
    edgeOk2 (srcσ wkSc2_9.S0 [(646, (.reg .rcx)), (649, (.lit (.bin .sub .W64 (.ptr 27 896) (.lit 384))))]) (sd 2).z4C (sd 2).z4C 27 wkSc2_9.S0
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okSc2_9_1 :
    edgeOk2 (srcσ wkSc2_9.S1 []) (sd 2).z4C (sd 2).zjC 27 wkSc2_9.S1
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okSc2_9_2 :
    edgeOk2 (srcσ wkSc2_9.S2 [(650, (.reg .rcx)), (651, (.reg .rdx)), (648, (.reg .rax))]) (sd 2).z4C (sd 2).z1C 28 wkSc2_9.S2
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okSc2_10_0 :
    edgeOk2 (srcσ wkSc2_10.S0 [(651, (.reg .rdx))]) (sd 2).z1C (sd 2).z1C 28 wkSc2_10.S0
      [(27, 0, 8)] = true := by
  decide +kernel

theorem okSc2_10_1 :
    edgeOk2 (srcσ wkSc2_10.S0 []) (sd 2).z1C (sd 2).zjC 27 wkSc2_10.S0
      [(27, 0, 8)] = true := by
  decide +kernel

theorem okCSc2_11_0 :
    callOk2 (srcσ wkSc2_11.S0 []) [] [] (sd 2).zjC ((sdCs 2).getD 1 qs) 27 wkSc2_11.S0
      [(9, 0, 8), (24, 0, 1), (8, 224, 2144)] [] [] = true := by
  decide +kernel

theorem okSc2_11_1 :
    edgeOk2 (srcσ wkSc2_11.S1 []) (sd 2).zjC ((sdCs 2).getD 0 qs) 27 wkSc2_11.S1
      [(24, 0, 1), (8, 224, 2144)] = true := by
  decide +kernel

theorem okSc2_12_0 :
    edgeOk2 (srcσ wkSc2_12.S0 [(268, (.lit (.var 255)))]) ((sdCs 2).getD 0 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_12.S0
      [(8, 216, 224)] = true := by
  decide +kernel

theorem okSc2_12_1 :
    edgeOk2 (snapσ ((sdCs 2).getD 0 qs) wkSc2_12.S1) ((sdCs 2).getD 0 qs) snSc2_12_1 27 wkSc2_12.S1 [(8, 216, 224)] = true := by
  decide +kernel

theorem okCSc2_12_1_0 :
    callOk2 (srcσ wkSc2_12_1.S0 [(268, (.lit (.var 255)))]) [] [] snSc2_12_1 ((sdCs 2).getD 17 qs) 27 wkSc2_12_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_12_2 :
    edgeOk2 (srcσ wkSc2_12.S2 [(268, (.lit (.var 255)))]) ((sdCs 2).getD 0 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_12.S2
      [(8, 216, 224)] = true := by
  decide +kernel

theorem okSc2_12_3 :
    edgeOk2 (snapσ ((sdCs 2).getD 0 qs) wkSc2_12.S3) ((sdCs 2).getD 0 qs) snSc2_12_3 27 wkSc2_12.S3 [(8, 216, 224)] = true := by
  decide +kernel

theorem okCSc2_12_3_0 :
    callOk2 (srcσ wkSc2_12_3.S0 [(268, (.lit (.var 255)))]) [] [] snSc2_12_3 ((sdCs 2).getD 17 qs) 27 wkSc2_12_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_12_4 :
    edgeOk2 (snapσ ((sdCs 2).getD 0 qs) wkSc2_12.S4) ((sdCs 2).getD 0 qs) snSc2_12_4 27 wkSc2_12.S4 [(8, 216, 224)] = true := by
  decide +kernel

theorem okCSc2_12_4_0 :
    callOk2 (srcσ wkSc2_12_4.S0 []) [] [] snSc2_12_4 ((sdCs 2).getD 2 qs) 27 wkSc2_12_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_12_5 :
    edgeOk2 (srcσ wkSc2_12.S5 [(229, (.reg .r15)), (229, (.lit (.load 22 0 8)))]) ((sdCs 2).getD 0 qs) ((sdCs 2).getD 20 qs) 26 wkSc2_12.S5
      [(8, 216, 224)] = true := by
  decide +kernel

theorem okSc2_13_0 :
    edgeOk2 (srcσ wkSc2_13.S0 []) ((sdCs 2).getD 1 qs) ((sdCs 2).getD 0 qs) 27 wkSc2_13.S0
      [] = true := by
  decide +kernel

theorem okSc2_14_0 :
    edgeOk2 (srcσ wkSc2_14.S0 [(229, (.reg .r15)), (229, (.lit (.load 22 0 8)))]) ((sdCs 2).getD 2 qs) ((sdCs 2).getD 20 qs) 26 wkSc2_14.S0
      [] = true := by
  decide +kernel

theorem okSc2_15_2 :
    edgeOk2 (srcσ wkSc2_15.S2 [(269, (.reg .r14)), (270, (.reg .rbx)), (271, (.reg .r12)), (268, (.lit (.lit 0))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) ((sdCs 2).getD 3 qs) ((sdCs 2).getD 6 qs) 27 wkSc2_15.S2
      [(26, 0, 536), (8, 40, 1448)] = true := by
  decide +kernel

theorem okSc2_15_3 :
    edgeOk2 (srcσ wkSc2_15.S3 [(268, (.lit (.lit 0)))]) ((sdCs 2).getD 3 qs) ((sdCs 2).getD 5 qs) 27 wkSc2_15.S3
      [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by
  decide +kernel

theorem okCSc2_15_4 :
    callOk2 (srcσ wkSc2_15.S4 []) [] [] ((sdCs 2).getD 3 qs) ((sdCs 2).getD 4 qs) 27 wkSc2_15.S4
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_16_1 :
    edgeOk2 (srcσ wkSc2_16.S1 [(269, (.reg .r14)), (270, (.reg .rbx)), (271, (.reg .r12)), (268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1)))))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) ((sdCs 2).getD 4 qs) ((sdCs 2).getD 6 qs) 27 wkSc2_16.S1
      [(26, 0, 536), (8, 40, 1448)] = true := by
  decide +kernel

theorem okSc2_16_2 :
    edgeOk2 (srcσ wkSc2_16.S2 [(268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1))))))]) ((sdCs 2).getD 4 qs) ((sdCs 2).getD 5 qs) 27 wkSc2_16.S2
      [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by
  decide +kernel

theorem okCSc2_17_0 :
    callOk2 (srcσ wkSc2_17.S0 []) [] [] ((sdCs 2).getD 5 qs) ((sdCs 2).getD 8 qs) 27 wkSc2_17.S0
      [(9, 0, 8)] [(26, 0, 640)] [] = true := by
  decide +kernel

theorem okSc2_18_0 :
    edgeOk2 (srcσ wkSc2_18.S0 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 6 qs) ((sdCs 2).getD 5 qs) 27 wkSc2_18.S0
      [] = true := by
  decide +kernel

theorem okSc2_18_1 :
    edgeOk2 (srcσ wkSc2_18.S0 [(270, (.reg .rbx)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 6 qs) ((sdCs 2).getD 6 qs) 29 wkSc2_18.S0
      [] = true := by
  decide +kernel

theorem okSc2_18_2 :
    edgeOk2 (srcσ wkSc2_18.S1 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 6 qs) ((sdCs 2).getD 5 qs) 27 wkSc2_18.S1
      [] = true := by
  decide +kernel

theorem okSc2_18_3 :
    edgeOk2 (srcσ wkSc2_18.S1 [(270, (.reg .rbx)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 6 qs) ((sdCs 2).getD 6 qs) 29 wkSc2_18.S1
      [] = true := by
  decide +kernel

theorem okSc2_18_4 :
    edgeOk2 (srcσ wkSc2_18.S2 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 6 qs) ((sdCs 2).getD 5 qs) 27 wkSc2_18.S2
      [(28, 40, 44)] = true := by
  decide +kernel

theorem okSc2_18_5 :
    edgeOk2 (srcσ wkSc2_18.S2 [(270, (.reg .rbx)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 6 qs) ((sdCs 2).getD 6 qs) 29 wkSc2_18.S2
      [(28, 40, 44)] = true := by
  decide +kernel

theorem okCSc2_18_6 :
    callOk2 (srcσ wkSc2_18.S3 []) [] [] ((sdCs 2).getD 6 qs) ((sdCs 2).getD 7 qs) 27 wkSc2_18.S3
      [(9, 0, 8), (28, 40, 44)] [] [] = true := by
  decide +kernel

theorem rspSc2_0_S1 : wkSc2_0.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_1_S0 : wkSc2_1.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_2_S1 : wkSc2_2.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_3_S0 : wkSc2_3.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_7_S0 : wkSc2_7.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_7_S1 : wkSc2_7.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_15_S0 : wkSc2_15.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_15_S1 : wkSc2_15.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_16_S0 : wkSc2_16.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_16_S3 : wkSc2_16.S3.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkSc2_2_0 : edgeQK (snapσ (sp 2) wkSc2_2.S0) (sp 2) snSc2_2_0 26 [(8, 40, 1696)] = true := by decide +kernel
theorem qkSc2_2_3 : edgeQK (snapσ (sp 2) wkSc2_2.S3) (sp 2) snSc2_2_3 26 [(8, 40, 1696)] = true := by decide +kernel
theorem qkSc2_12_1 : edgeQK (snapσ ((sdCs 2).getD 0 qs) wkSc2_12.S1) ((sdCs 2).getD 0 qs) snSc2_12_1 27 [(8, 216, 224)] = true := by decide +kernel
theorem qkSc2_12_3 : edgeQK (snapσ ((sdCs 2).getD 0 qs) wkSc2_12.S3) ((sdCs 2).getD 0 qs) snSc2_12_3 27 [(8, 216, 224)] = true := by decide +kernel
theorem qkSc2_12_4 : edgeQK (snapσ ((sdCs 2).getD 0 qs) wkSc2_12.S4) ((sdCs 2).getD 0 qs) snSc2_12_4 27 [(8, 216, 224)] = true := by decide +kernel

end

/-! ## The `Pool`-writing edges, each checked by `edgeW` (`q_leafPool`) -/

public section

theorem pwSc2_15_3 : edgeW (srcσ wkSc2_15.S3 [(268, (.lit (.lit 0)))]) ((sdCs 2).getD 3 qs) ((sdCs 2).getD 5 qs) 27 [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel
theorem pwSc2_16_2 : edgeW (srcσ wkSc2_16.S2 [(268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1))))))]) ((sdCs 2).getD 4 qs) ((sdCs 2).getD 5 qs) 27 [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
