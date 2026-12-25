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
# `gkr::prove_products_with`: `Q`'s walks (part 1 of 3, walks 0 to 18), `round_message_scalar` of tree 0 and its dispatch

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkSc0_0 := run code jumpTargets stops (sc 0 3283).i (sc 0 3283).S
sym_walk wkSc0_0_d2 := run code jumpTargets stops 3344 (afterDiv 691 692 wkSc0_0.S2)
sym_walk wkSc0_0_d2_0 := run code jumpTargets stops 3418 (afterDiv 693 694 wkSc0_0_d2.S0)
sym_walk wkSc0_0_d2_1 := run code jumpTargets stops 3373 (afterDiv 693 694 wkSc0_0_d2.S1)
sym_walk wkSc0_0_d3 := run code jumpTargets stops 3298 (afterDiv 691 692 wkSc0_0.S3)
sym_walk wkSc0_0_d3_0 := run code jumpTargets stops 3418 (afterDiv 693 694 wkSc0_0_d3.S0)
sym_walk wkSc0_0_d3_1 := run code jumpTargets stops 3373 (afterDiv 693 694 wkSc0_0_d3.S1)
sym_walk wkSc0_1 := run code jumpTargets stops (sc 0 4890).i (sc 0 4890).S
sym_walk wkSc0_1_d1 := run code jumpTargets stops 3344 (afterDiv 691 692 wkSc0_1.S1)
sym_walk wkSc0_1_d1_0 := run code jumpTargets stops 3418 (afterDiv 693 694 wkSc0_1_d1.S0)
sym_walk wkSc0_1_d1_1 := run code jumpTargets stops 3373 (afterDiv 693 694 wkSc0_1_d1.S1)
sym_walk wkSc0_1_d2 := run code jumpTargets stops 3298 (afterDiv 691 692 wkSc0_1.S2)
sym_walk wkSc0_1_d2_0 := run code jumpTargets stops 3418 (afterDiv 693 694 wkSc0_1_d2.S0)
sym_walk wkSc0_1_d2_1 := run code jumpTargets stops 3373 (afterDiv 693 694 wkSc0_1_d2.S1)
sym_walk wkSc0_2 := run code jumpTargets (stops ++ calls) (sp 0).i (sp 0).S
@[expose] public section

def snSc0_2_0 : Cut2 := snap (sp 0) wkSc0_2.S0 4896

end

sym_walk wkSc0_2_0 := run code jumpTargets stops snSc0_2_0.i snSc0_2_0.S
@[expose] public section

def snSc0_2_3 : Cut2 := snap (sp 0) wkSc0_2.S3 3409

end

sym_walk wkSc0_2_3 := run code jumpTargets stops snSc0_2_3.i snSc0_2_3.S
sym_walk wkSc0_3 := run code jumpTargets stops (sp' 0).i (sp' 0).S
sym_walk wkSc0_4 := run code jumpTargets stops (ss 0).i (ss 0).S
sym_walk wkSc0_5 := run code jumpTargets stops (sl 0 3438).i (sl 0 3438).S
sym_walk wkSc0_6 := run code jumpTargets stops (sl 0 3444).i (sl 0 3444).S
sym_walk wkSc0_7 := run code jumpTargets stops (spm 0).i (spm 0).S
sym_walk wkSc0_8 := run code jumpTargets stops (sd 0).zC.i (sd 0).zC.S
sym_walk wkSc0_9 := run code jumpTargets stops (sd 0).z4C.i (sd 0).z4C.S
sym_walk wkSc0_10 := run code jumpTargets stops (sd 0).z1C.i (sd 0).z1C.S
sym_walk wkSc0_11 := run code jumpTargets stops (sd 0).zjC.i (sd 0).zjC.S
sym_walk wkSc0_12 := run code jumpTargets (stops ++ calls) ((sdCs 0).getD 0 qs).i ((sdCs 0).getD 0 qs).S
@[expose] public section

def snSc0_12_1 : Cut2 := snap ((sdCs 0).getD 0 qs) wkSc0_12.S1 3964

end

sym_walk wkSc0_12_1 := run code jumpTargets stops snSc0_12_1.i snSc0_12_1.S
@[expose] public section

def snSc0_12_3 : Cut2 := snap ((sdCs 0).getD 0 qs) wkSc0_12.S3 3964

end

sym_walk wkSc0_12_3 := run code jumpTargets stops snSc0_12_3.i snSc0_12_3.S
@[expose] public section

def snSc0_12_4 : Cut2 := snap ((sdCs 0).getD 0 qs) wkSc0_12.S4 4927

end

sym_walk wkSc0_12_4 := run code jumpTargets stops snSc0_12_4.i snSc0_12_4.S
sym_walk wkSc0_13 := run code jumpTargets stops ((sdCs 0).getD 1 qs).i ((sdCs 0).getD 1 qs).S
sym_walk wkSc0_14 := run code jumpTargets stops ((sdCs 0).getD 2 qs).i ((sdCs 0).getD 2 qs).S
sym_walk wkSc0_15 := run code jumpTargets stops ((sdCs 0).getD 3 qs).i ((sdCs 0).getD 3 qs).S
sym_walk wkSc0_16 := run code jumpTargets stops ((sdCs 0).getD 4 qs).i ((sdCs 0).getD 4 qs).S
sym_walk wkSc0_17 := run code jumpTargets stops ((sdCs 0).getD 5 qs).i ((sdCs 0).getD 5 qs).S
sym_walk wkSc0_18 := run code jumpTargets stops ((sdCs 0).getD 6 qs).i ((sdCs 0).getD 6 qs).S
public section

theorem okCSc0_0_0 :
    callOk2 (srcσ wkSc0_0.S0 []) [] [] (sc 0 3283) (sc 0 4890) 26 wkSc0_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_0_d2_0_0 :
    edgeOk2 (srcσ wkSc0_0_d2_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 3283) (sp 0) 26 wkSc0_0_d2_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_0_d2_0_1 :
    edgeOk2 (srcσ wkSc0_0_d2_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 3283) (ss 0) 26 wkSc0_0_d2_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_0_d2_1_0 :
    edgeOk2 (srcσ wkSc0_0_d2_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 3283) (ss 0) 26 wkSc0_0_d2_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_0_d2_1_1 :
    edgeOk2 (srcσ wkSc0_0_d2_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 3283) (sp 0) 26 wkSc0_0_d2_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_0_d3_0_0 :
    edgeOk2 (srcσ wkSc0_0_d3_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 3283) (sp 0) 26 wkSc0_0_d3_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_0_d3_0_1 :
    edgeOk2 (srcσ wkSc0_0_d3_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 3283) (ss 0) 26 wkSc0_0_d3_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_0_d3_1_0 :
    edgeOk2 (srcσ wkSc0_0_d3_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 3283) (ss 0) 26 wkSc0_0_d3_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_0_d3_1_1 :
    edgeOk2 (srcσ wkSc0_0_d3_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 3283) (sp 0) 26 wkSc0_0_d3_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_1_d1_0_0 :
    edgeOk2 (srcσ wkSc0_1_d1_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 4890) (sp 0) 26 wkSc0_1_d1_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_1_d1_0_1 :
    edgeOk2 (srcσ wkSc0_1_d1_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 4890) (ss 0) 26 wkSc0_1_d1_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_1_d1_1_0 :
    edgeOk2 (srcσ wkSc0_1_d1_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 4890) (ss 0) 26 wkSc0_1_d1_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_1_d1_1_1 :
    edgeOk2 (srcσ wkSc0_1_d1_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 4890) (sp 0) 26 wkSc0_1_d1_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_1_d2_0_0 :
    edgeOk2 (srcσ wkSc0_1_d2_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 4890) (sp 0) 26 wkSc0_1_d2_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_1_d2_0_1 :
    edgeOk2 (srcσ wkSc0_1_d2_0.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 4890) (ss 0) 26 wkSc0_1_d2_0.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_1_d2_1_0 :
    edgeOk2 (srcσ wkSc0_1_d2_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 4890) (ss 0) 26 wkSc0_1_d2_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_1_d2_1_1 :
    edgeOk2 (srcσ wkSc0_1_d2_1.S0 [(255, (.reg .rcx)), (253, (.reg .r12)), (254, (.word 128))]) (sc 0 4890) (sp 0) 26 wkSc0_1_d2_1.S0
      [(8, 128, 1768)] = true := by
  decide +kernel

theorem okSc0_2_0 :
    edgeOk2 (snapσ (sp 0) wkSc0_2.S0) (sp 0) snSc0_2_0 26 wkSc0_2.S0 [(8, 40, 1696)] = true := by
  decide +kernel

theorem okCSc0_2_0_0 :
    callOk2 (srcσ wkSc0_2_0.S0 []) [] [] snSc0_2_0 (sp' 0) 26 wkSc0_2_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_2_2 :
    edgeOk2 (srcσ wkSc0_2.S2 [(645, (.reg .r8)), (258, (.reg .rax)), (259, (.reg .r14)), (260, (.word 48)), (690, (.word 56)), (229, (.lit (.var 229)))]) (sp 0) (sd 0).zC 26 wkSc0_2.S2
      [(8, 40, 1696)] = true := by
  decide +kernel

theorem okSc0_2_3 :
    edgeOk2 (snapσ (sp 0) wkSc0_2.S3) (sp 0) snSc0_2_3 26 wkSc0_2.S3 [(8, 40, 1696)] = true := by
  decide +kernel

theorem okCSc0_2_3_0 :
    callOk2 (srcσ wkSc0_2_3.S0 [(259, (.reg .r14)), (260, (.lit (.var 907))), (258, (.lit (.bin .add .W64 (.var 906) (.var 907))))]) [(.rax, 251)] [(8, 1472, 645)] snSc0_2_3 (spm 0) 26 wkSc0_2_3.S0
      [(9, 0, 8)] [(8, 1472, 1480)] [] = true := by
  decide +kernel

theorem okSc0_3_1 :
    edgeOk2 (srcσ wkSc0_3.S1 [(645, (.reg .r8)), (258, (.reg .rax)), (259, (.reg .r14)), (260, (.word 48)), (690, (.word 56)), (229, (.lit (.var 229)))]) (sp' 0) (sd 0).zC 26 wkSc0_3.S1
      [(8, 48, 168)] = true := by
  decide +kernel

theorem okCSc0_3_2 :
    callOk2 (srcσ wkSc0_3.S2 [(259, (.reg .r14)), (260, (.lit (.load 21 0 8))), (258, (.lit (.bin .add .W64 (.load 21 8 8) (.load 21 0 8))))]) [(.rax, 251)] [(8, 1472, 645)] (sp' 0) (spm 0) 26 wkSc0_3.S2
      [(9, 0, 8), (8, 48, 1480)] [(8, 1472, 1480)] [] = true := by
  decide +kernel

theorem okSc0_4_0 :
    edgeOk2 (srcσ wkSc0_4.S0 []) (ss 0) (ta 0) 26 wkSc0_4.S0
      [(8, 1088, 2376)] = true := by
  decide +kernel

theorem okSc0_4_1 :
    edgeOk2 (srcσ wkSc0_4.S1 [(256, (.reg .r15))]) (ss 0) (sl 0 3438) 26 wkSc0_4.S1
      [(8, 1088, 2376)] = true := by
  decide +kernel

theorem okCSc0_5_0 :
    callOk2 (srcσ wkSc0_5.S0 []) [] [] (sl 0 3438) (sl 0 3444) 26 wkSc0_5.S0
      [(9, 0, 8)] [(8, 1472, 1568)] [] = true := by
  decide +kernel

theorem okSc0_6_0 :
    edgeOk2 (srcσ wkSc0_6.S0 [(256, (.reg .r15))]) (sl 0 3444) (sl 0 3438) 26 wkSc0_6.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okSc0_6_1 :
    edgeOk2 (srcσ wkSc0_6.S0 []) (sl 0 3444) (ta 0) 26 wkSc0_6.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okSc0_7_2 :
    edgeOk2 (srcσ wkSc0_7.S1 [(690, (.word 56)), (229, (.lit (.var 229)))]) (spm 0) (sd 0).zC 26 wkSc0_7.S1
      [(8, 56, 64)] = true := by
  decide +kernel

theorem okSc0_8_0 :
    edgeOk2 (srcσ wkSc0_8.S0 []) (sd 0).zC (sd 0).zjC 27 wkSc0_8.S0
      [] = true := by
  decide +kernel

theorem okSc0_8_1 :
    edgeOk2 (srcσ wkSc0_8.S1 [(646, (.reg .rcx)), (647, (.reg .rdx)), (648, (.reg .rax)), (649, (.lit (.bin .sub .W64 (.bin .add .W64 (.var 645) (.lit 384)) (.lit 384))))]) (sd 0).zC (sd 0).z4C 27 wkSc0_8.S1
      [] = true := by
  decide +kernel

theorem okSc0_8_2 :
    edgeOk2 (srcσ wkSc0_8.S2 [(650, (.reg .rcx)), (651, (.reg .rdx)), (648, (.reg .rax)), (649, (.lit (.bin .add .W64 (.var 645) (.lit 0))))]) (sd 0).zC (sd 0).z1C 27 wkSc0_8.S2
      [] = true := by
  decide +kernel

theorem okSc0_9_0 :
    edgeOk2 (srcσ wkSc0_9.S0 [(646, (.reg .rcx)), (649, (.lit (.bin .sub .W64 (.ptr 27 896) (.lit 384))))]) (sd 0).z4C (sd 0).z4C 27 wkSc0_9.S0
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okSc0_9_1 :
    edgeOk2 (srcσ wkSc0_9.S1 []) (sd 0).z4C (sd 0).zjC 27 wkSc0_9.S1
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okSc0_9_2 :
    edgeOk2 (srcσ wkSc0_9.S2 [(650, (.reg .rcx)), (651, (.reg .rdx)), (648, (.reg .rax))]) (sd 0).z4C (sd 0).z1C 28 wkSc0_9.S2
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okSc0_10_0 :
    edgeOk2 (srcσ wkSc0_10.S0 [(651, (.reg .rdx))]) (sd 0).z1C (sd 0).z1C 28 wkSc0_10.S0
      [(27, 0, 8)] = true := by
  decide +kernel

theorem okSc0_10_1 :
    edgeOk2 (srcσ wkSc0_10.S0 []) (sd 0).z1C (sd 0).zjC 27 wkSc0_10.S0
      [(27, 0, 8)] = true := by
  decide +kernel

theorem okCSc0_11_0 :
    callOk2 (srcσ wkSc0_11.S0 []) [] [] (sd 0).zjC ((sdCs 0).getD 1 qs) 27 wkSc0_11.S0
      [(9, 0, 8), (24, 0, 1), (8, 224, 2144)] [] [] = true := by
  decide +kernel

theorem okSc0_11_1 :
    edgeOk2 (srcσ wkSc0_11.S1 []) (sd 0).zjC ((sdCs 0).getD 0 qs) 27 wkSc0_11.S1
      [(24, 0, 1), (8, 224, 2144)] = true := by
  decide +kernel

theorem okSc0_12_0 :
    edgeOk2 (srcσ wkSc0_12.S0 [(268, (.lit (.var 255)))]) ((sdCs 0).getD 0 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_12.S0
      [(8, 216, 224)] = true := by
  decide +kernel

theorem okSc0_12_1 :
    edgeOk2 (snapσ ((sdCs 0).getD 0 qs) wkSc0_12.S1) ((sdCs 0).getD 0 qs) snSc0_12_1 27 wkSc0_12.S1 [(8, 216, 224)] = true := by
  decide +kernel

theorem okCSc0_12_1_0 :
    callOk2 (srcσ wkSc0_12_1.S0 [(268, (.lit (.var 255)))]) [] [] snSc0_12_1 ((sdCs 0).getD 17 qs) 27 wkSc0_12_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_12_2 :
    edgeOk2 (srcσ wkSc0_12.S2 [(268, (.lit (.var 255)))]) ((sdCs 0).getD 0 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_12.S2
      [(8, 216, 224)] = true := by
  decide +kernel

theorem okSc0_12_3 :
    edgeOk2 (snapσ ((sdCs 0).getD 0 qs) wkSc0_12.S3) ((sdCs 0).getD 0 qs) snSc0_12_3 27 wkSc0_12.S3 [(8, 216, 224)] = true := by
  decide +kernel

theorem okCSc0_12_3_0 :
    callOk2 (srcσ wkSc0_12_3.S0 [(268, (.lit (.var 255)))]) [] [] snSc0_12_3 ((sdCs 0).getD 17 qs) 27 wkSc0_12_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_12_4 :
    edgeOk2 (snapσ ((sdCs 0).getD 0 qs) wkSc0_12.S4) ((sdCs 0).getD 0 qs) snSc0_12_4 27 wkSc0_12.S4 [(8, 216, 224)] = true := by
  decide +kernel

theorem okCSc0_12_4_0 :
    callOk2 (srcσ wkSc0_12_4.S0 []) [] [] snSc0_12_4 ((sdCs 0).getD 2 qs) 27 wkSc0_12_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_12_5 :
    edgeOk2 (srcσ wkSc0_12.S5 [(229, (.reg .r15)), (229, (.lit (.load 22 0 8)))]) ((sdCs 0).getD 0 qs) ((sdCs 0).getD 20 qs) 26 wkSc0_12.S5
      [(8, 216, 224)] = true := by
  decide +kernel

theorem okSc0_13_0 :
    edgeOk2 (srcσ wkSc0_13.S0 []) ((sdCs 0).getD 1 qs) ((sdCs 0).getD 0 qs) 27 wkSc0_13.S0
      [] = true := by
  decide +kernel

theorem okSc0_14_0 :
    edgeOk2 (srcσ wkSc0_14.S0 [(229, (.reg .r15)), (229, (.lit (.load 22 0 8)))]) ((sdCs 0).getD 2 qs) ((sdCs 0).getD 20 qs) 26 wkSc0_14.S0
      [] = true := by
  decide +kernel

theorem okSc0_15_2 :
    edgeOk2 (srcσ wkSc0_15.S2 [(269, (.reg .r14)), (270, (.reg .rbx)), (271, (.reg .r12)), (268, (.lit (.lit 0))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) ((sdCs 0).getD 3 qs) ((sdCs 0).getD 6 qs) 27 wkSc0_15.S2
      [(26, 0, 536), (8, 40, 1448)] = true := by
  decide +kernel

theorem okSc0_15_3 :
    edgeOk2 (srcσ wkSc0_15.S3 [(268, (.lit (.lit 0)))]) ((sdCs 0).getD 3 qs) ((sdCs 0).getD 5 qs) 27 wkSc0_15.S3
      [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by
  decide +kernel

theorem okCSc0_15_4 :
    callOk2 (srcσ wkSc0_15.S4 []) [] [] ((sdCs 0).getD 3 qs) ((sdCs 0).getD 4 qs) 27 wkSc0_15.S4
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_16_1 :
    edgeOk2 (srcσ wkSc0_16.S1 [(269, (.reg .r14)), (270, (.reg .rbx)), (271, (.reg .r12)), (268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1)))))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) ((sdCs 0).getD 4 qs) ((sdCs 0).getD 6 qs) 27 wkSc0_16.S1
      [(26, 0, 536), (8, 40, 1448)] = true := by
  decide +kernel

theorem okSc0_16_2 :
    edgeOk2 (srcσ wkSc0_16.S2 [(268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1))))))]) ((sdCs 0).getD 4 qs) ((sdCs 0).getD 5 qs) 27 wkSc0_16.S2
      [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by
  decide +kernel

theorem okCSc0_17_0 :
    callOk2 (srcσ wkSc0_17.S0 []) [] [] ((sdCs 0).getD 5 qs) ((sdCs 0).getD 8 qs) 27 wkSc0_17.S0
      [(9, 0, 8)] [(26, 0, 640)] [] = true := by
  decide +kernel

theorem okSc0_18_0 :
    edgeOk2 (srcσ wkSc0_18.S0 [(268, (.lit (.var 268)))]) ((sdCs 0).getD 6 qs) ((sdCs 0).getD 5 qs) 27 wkSc0_18.S0
      [] = true := by
  decide +kernel

theorem okSc0_18_1 :
    edgeOk2 (srcσ wkSc0_18.S0 [(270, (.reg .rbx)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 6 qs) ((sdCs 0).getD 6 qs) 29 wkSc0_18.S0
      [] = true := by
  decide +kernel

theorem okSc0_18_2 :
    edgeOk2 (srcσ wkSc0_18.S1 [(268, (.lit (.var 268)))]) ((sdCs 0).getD 6 qs) ((sdCs 0).getD 5 qs) 27 wkSc0_18.S1
      [] = true := by
  decide +kernel

theorem okSc0_18_3 :
    edgeOk2 (srcσ wkSc0_18.S1 [(270, (.reg .rbx)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 6 qs) ((sdCs 0).getD 6 qs) 29 wkSc0_18.S1
      [] = true := by
  decide +kernel

theorem okSc0_18_4 :
    edgeOk2 (srcσ wkSc0_18.S2 [(268, (.lit (.var 268)))]) ((sdCs 0).getD 6 qs) ((sdCs 0).getD 5 qs) 27 wkSc0_18.S2
      [(28, 40, 44)] = true := by
  decide +kernel

theorem okSc0_18_5 :
    edgeOk2 (srcσ wkSc0_18.S2 [(270, (.reg .rbx)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 6 qs) ((sdCs 0).getD 6 qs) 29 wkSc0_18.S2
      [(28, 40, 44)] = true := by
  decide +kernel

theorem okCSc0_18_6 :
    callOk2 (srcσ wkSc0_18.S3 []) [] [] ((sdCs 0).getD 6 qs) ((sdCs 0).getD 7 qs) 27 wkSc0_18.S3
      [(9, 0, 8), (28, 40, 44)] [] [] = true := by
  decide +kernel

theorem rspSc0_0_S1 : wkSc0_0.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_1_S0 : wkSc0_1.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_2_S1 : wkSc0_2.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_3_S0 : wkSc0_3.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_7_S0 : wkSc0_7.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_7_S1 : wkSc0_7.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_15_S0 : wkSc0_15.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_15_S1 : wkSc0_15.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_16_S0 : wkSc0_16.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_16_S3 : wkSc0_16.S3.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkSc0_2_0 : edgeQK (snapσ (sp 0) wkSc0_2.S0) (sp 0) snSc0_2_0 26 [(8, 40, 1696)] = true := by decide +kernel
theorem qkSc0_2_3 : edgeQK (snapσ (sp 0) wkSc0_2.S3) (sp 0) snSc0_2_3 26 [(8, 40, 1696)] = true := by decide +kernel
theorem qkSc0_12_1 : edgeQK (snapσ ((sdCs 0).getD 0 qs) wkSc0_12.S1) ((sdCs 0).getD 0 qs) snSc0_12_1 27 [(8, 216, 224)] = true := by decide +kernel
theorem qkSc0_12_3 : edgeQK (snapσ ((sdCs 0).getD 0 qs) wkSc0_12.S3) ((sdCs 0).getD 0 qs) snSc0_12_3 27 [(8, 216, 224)] = true := by decide +kernel
theorem qkSc0_12_4 : edgeQK (snapσ ((sdCs 0).getD 0 qs) wkSc0_12.S4) ((sdCs 0).getD 0 qs) snSc0_12_4 27 [(8, 216, 224)] = true := by decide +kernel

end

/-! ## The `Pool`-writing edges, each checked by `edgeW` (`q_leafPool`) -/

public section

theorem pwSc0_15_3 : edgeW (srcσ wkSc0_15.S3 [(268, (.lit (.lit 0)))]) ((sdCs 0).getD 3 qs) ((sdCs 0).getD 5 qs) 27 [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel
theorem pwSc0_16_2 : edgeW (srcσ wkSc0_16.S2 [(268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1))))))]) ((sdCs 0).getD 4 qs) ((sdCs 0).getD 5 qs) 27 [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
