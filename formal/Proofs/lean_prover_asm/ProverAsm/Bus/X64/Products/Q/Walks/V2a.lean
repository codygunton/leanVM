module

public import ProverAsm.Bus.X64.Products.Q.Cuts
public import ProverAsm.Bus.X64.Products.Q.EdgeQ
public import ProverAsm.Bus.X64.Products.RL.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.Products.Q.Cuts
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `Q`'s walks (part 1 of 3, walks 0 to 20), `vertical::message` of tree 2 and its dispatch

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkV2_0 := run code jumpTargets (stops ++ calls) (tl 2).i (tl 2).S
@[expose] public section

def snV2_0_0 : Cut2 := snap (tl 2) wkV2_0.S0 3282

end

sym_walk wkV2_0_0 := run code jumpTargets stops snV2_0_0.i snV2_0_0.S
@[expose] public section

def snV2_0_3 : Cut2 := snap (tl 2) wkV2_0.S3 4893

end

sym_walk wkV2_0_3 := run code jumpTargets stops snV2_0_3.i snV2_0_3.S
sym_walk wkV2_1 := run code jumpTargets stops (tn 2).i (tn 2).S
sym_walk wkV2_2 := run code jumpTargets stops (vt 2).i (vt 2).S
sym_walk wkV2_3 := run code jumpTargets stops (vti 2).i (vti 2).S
sym_walk wkV2_4 := run code jumpTargets stops (vpm 2).i (vpm 2).S
sym_walk wkV2_5 := run code jumpTargets stops (vs 2 3321).i (vs 2 3321).S
sym_walk wkV2_6 := run code jumpTargets stops (vs 2 3327).i (vs 2 3327).S
sym_walk wkV2_7 := run code jumpTargets stops (vd 2).zC.i (vd 2).zC.S
sym_walk wkV2_8 := run code jumpTargets stops (vd 2).z4C.i (vd 2).z4C.S
sym_walk wkV2_9 := run code jumpTargets stops (vd 2).z1C.i (vd 2).z1C.S
sym_walk wkV2_10 := run code jumpTargets stops (vd 2).zjC.i (vd 2).zjC.S
sym_walk wkV2_11 := run code jumpTargets (stops ++ calls) (((vd 2).cs id).getD 0 qs).i (((vd 2).cs id).getD 0 qs).S
@[expose] public section

def snV2_11_1 : Cut2 := snap (((vd 2).cs id).getD 0 qs) wkV2_11.S1 3650

end

sym_walk wkV2_11_1 := run code jumpTargets stops snV2_11_1.i snV2_11_1.S
@[expose] public section

def snV2_11_3 : Cut2 := snap (((vd 2).cs id).getD 0 qs) wkV2_11.S3 3650

end

sym_walk wkV2_11_3 := run code jumpTargets stops snV2_11_3.i snV2_11_3.S
@[expose] public section

def snV2_11_4 : Cut2 := snap (((vd 2).cs id).getD 0 qs) wkV2_11.S4 4907

end

sym_walk wkV2_11_4 := run code jumpTargets stops snV2_11_4.i snV2_11_4.S
sym_walk wkV2_12 := run code jumpTargets stops (((vd 2).cs id).getD 1 qs).i (((vd 2).cs id).getD 1 qs).S
sym_walk wkV2_13 := run code jumpTargets stops (((vd 2).cs id).getD 2 qs).i (((vd 2).cs id).getD 2 qs).S
sym_walk wkV2_14 := run code jumpTargets stops (((vd 2).cs id).getD 3 qs).i (((vd 2).cs id).getD 3 qs).S
sym_walk wkV2_15 := run code jumpTargets stops (((vd 2).cs id).getD 4 qs).i (((vd 2).cs id).getD 4 qs).S
sym_walk wkV2_16 := run code jumpTargets stops (((vd 2).cs id).getD 5 qs).i (((vd 2).cs id).getD 5 qs).S
sym_walk wkV2_17 := run code jumpTargets stops (((vd 2).cs id).getD 6 qs).i (((vd 2).cs id).getD 6 qs).S
sym_walk wkV2_18 := run code jumpTargets stops (((vd 2).cs id).getD 7 qs).i (((vd 2).cs id).getD 7 qs).S
sym_walk wkV2_19 := run code jumpTargets stops (((vd 2).cs id).getD 8 qs).i (((vd 2).cs id).getD 8 qs).S
sym_walk wkV2_20 := run code jumpTargets (stops ++ calls) (((vd 2).cs id).getD 9 qs).i (((vd 2).cs id).getD 9 qs).S
@[expose] public section

def snV2_20_0 : Cut2 := snap (((vd 2).cs id).getD 9 qs) wkV2_20.S0 4952

end

sym_walk wkV2_20_0 := run code jumpTargets stops snV2_20_0.i snV2_20_0.S
@[expose] public section

def snV2_20_2 : Cut2 := snap (((vd 2).cs id).getD 9 qs) wkV2_20.S2 5030

end

sym_walk wkV2_20_2 := run code jumpTargets stops snV2_20_2.i snV2_20_2.S
@[expose] public section

def snV2_20_3 : Cut2 := snap (((vd 2).cs id).getD 9 qs) wkV2_20.S3 4993

end

sym_walk wkV2_20_3 := run code jumpTargets stops snV2_20_3.i snV2_20_3.S
@[expose] public section

def snV2_20_6 : Cut2 := snap (((vd 2).cs id).getD 9 qs) wkV2_20.S5 5040

end

sym_walk wkV2_20_6 := run code jumpTargets stops snV2_20_6.i snV2_20_6.S
@[expose] public section

def snV2_20_7 : Cut2 := snap (((vd 2).cs id).getD 9 qs) wkV2_20.S3 4993

end

sym_walk wkV2_20_7 := run code jumpTargets stops snV2_20_7.i snV2_20_7.S
@[expose] public section

def snV2_20_10 : Cut2 := snap (((vd 2).cs id).getD 9 qs) wkV2_20.S6 4946

end

sym_walk wkV2_20_10 := run code jumpTargets stops snV2_20_10.i snV2_20_10.S
public section

theorem okV2_0_0 :
    edgeOk2 (snapσ (tl 2) wkV2_0.S0) (tl 2) snV2_0_0 26 wkV2_0.S0 [(8, 96, 2320)] = true := by
  decide +kernel

theorem okCV2_0_0_0 :
    callOk2 (srcσ wkV2_0_0.S0 []) [] [(8, 992, 242), (8, 1000, 243), (8, 1008, 244)] snV2_0_0 (sc 2 3283) 26 wkV2_0_0.S0
      [(9, 0, 8)] [(8, 992, 1016)] [] = true := by
  decide +kernel

theorem okV2_0_1 :
    edgeOk2 (srcσ wkV2_0.S1 []) (tl 2) (tn 2) 26 wkV2_0.S1
      [(8, 368, 2384)] = true := by
  decide +kernel

theorem okV2_0_2 :
    edgeOk2 (srcσ wkV2_0.S2 [(241, (.reg .rbx)), (257, (.reg .r12))]) (tl 2) (vs 2 3321) 26 wkV2_0.S2
      [(8, 368, 2384)] = true := by
  decide +kernel

theorem okV2_0_3 :
    edgeOk2 (snapσ (tl 2) wkV2_0.S3) (tl 2) snV2_0_3 26 wkV2_0.S3 [(8, 368, 2144)] = true := by
  decide +kernel

theorem okCV2_0_3_0 :
    callOk2 (srcσ wkV2_0_3.S0 [(257, (.reg .r12))]) [] [] snV2_0_3 (vti 2) 26 wkV2_0_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_0_4 :
    edgeOk2 (srcσ wkV2_0.S3 [(257, (.reg .r12))]) (tl 2) (vt 2) 26 wkV2_0.S3
      [(8, 368, 2144)] = true := by
  decide +kernel

theorem okV2_1_0 :
    edgeOk2 (srcσ wkV2_1.S0 []) (tn 2) (fin 5145) 26 wkV2_1.S0
      [(8, 32, 2536)] = true := by
  decide +kernel

theorem okCV2_1_1 :
    callOk2 (srcσ wkV2_1.S1 []) [] [] (tn 2) (fin 5145) 26 wkV2_1.S1
      [(9, 0, 8), (8, 32, 2536)] [] [] = true := by
  decide +kernel

theorem okV2_2_1 :
    edgeOk2 (srcσ wkV2_2.S1 [(645, (.reg .r8)), (258, (.reg .r14)), (259, (.reg .rbx)), (261, (.word 96)), (260, (.word 128)), (229, (.lit (.var 229)))]) (vt 2) (vd 2).zC 26 wkV2_2.S1
      [(8, 96, 136)] = true := by
  decide +kernel

theorem okCV2_2_2 :
    callOk2 (srcσ wkV2_2.S2 [(258, (.reg .r14)), (259, (.reg .rbx)), (260, (.lit (.load 21 0 8)))]) [(.rax, 251)] [(8, 1472, 645)] (vt 2) (vpm 2) 26 wkV2_2.S2
      [(9, 0, 8), (8, 128, 1480)] [(8, 1472, 1480)] [] = true := by
  decide +kernel

theorem okV2_3_0 :
    edgeOk2 (srcσ wkV2_3.S0 []) (vti 2) (vt 2) 26 wkV2_3.S0
      [] = true := by
  decide +kernel

theorem okV2_4_2 :
    edgeOk2 (srcσ wkV2_4.S1 [(261, (.word 96)), (229, (.lit (.var 229)))]) (vpm 2) (vd 2).zC 26 wkV2_4.S1
      [(8, 96, 104)] = true := by
  decide +kernel

theorem okCV2_5_0 :
    callOk2 (srcσ wkV2_5.S0 []) [] [] (vs 2 3321) (vs 2 3327) 26 wkV2_5.S0
      [(9, 0, 8)] [(8, 1472, 1568)] [] = true := by
  decide +kernel

theorem okV2_6_0 :
    edgeOk2 (srcσ wkV2_6.S0 [(241, (.reg .rbx))]) (vs 2 3327) (vs 2 3321) 26 wkV2_6.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okV2_6_1 :
    edgeOk2 (srcσ wkV2_6.S0 []) (vs 2 3327) (tn 2) 26 wkV2_6.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okV2_7_0 :
    edgeOk2 (srcσ wkV2_7.S0 []) (vd 2).zC (vd 2).zjC 27 wkV2_7.S0
      [] = true := by
  decide +kernel

theorem okV2_7_1 :
    edgeOk2 (srcσ wkV2_7.S1 [(646, (.reg .rcx)), (647, (.reg .rdx)), (648, (.reg .rax)), (649, (.lit (.bin .sub .W64 (.bin .add .W64 (.var 645) (.lit 384)) (.lit 384))))]) (vd 2).zC (vd 2).z4C 27 wkV2_7.S1
      [] = true := by
  decide +kernel

theorem okV2_7_2 :
    edgeOk2 (srcσ wkV2_7.S2 [(650, (.reg .rcx)), (651, (.reg .rdx)), (648, (.reg .rax)), (649, (.lit (.bin .add .W64 (.var 645) (.lit 0))))]) (vd 2).zC (vd 2).z1C 27 wkV2_7.S2
      [] = true := by
  decide +kernel

theorem okV2_8_0 :
    edgeOk2 (srcσ wkV2_8.S0 [(646, (.reg .rcx)), (649, (.lit (.bin .sub .W64 (.ptr 27 896) (.lit 384))))]) (vd 2).z4C (vd 2).z4C 27 wkV2_8.S0
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okV2_8_1 :
    edgeOk2 (srcσ wkV2_8.S1 []) (vd 2).z4C (vd 2).zjC 27 wkV2_8.S1
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okV2_8_2 :
    edgeOk2 (srcσ wkV2_8.S2 [(650, (.reg .rcx)), (651, (.reg .rdx)), (648, (.reg .rax))]) (vd 2).z4C (vd 2).z1C 28 wkV2_8.S2
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okV2_9_0 :
    edgeOk2 (srcσ wkV2_9.S0 [(651, (.reg .rdx))]) (vd 2).z1C (vd 2).z1C 28 wkV2_9.S0
      [(27, 0, 8)] = true := by
  decide +kernel

theorem okV2_9_1 :
    edgeOk2 (srcσ wkV2_9.S0 []) (vd 2).z1C (vd 2).zjC 27 wkV2_9.S0
      [(27, 0, 8)] = true := by
  decide +kernel

theorem okCV2_10_0 :
    callOk2 (srcσ wkV2_10.S0 []) [] [] (vd 2).zjC (((vd 2).cs id).getD 1 qs) 27 wkV2_10.S0
      [(9, 0, 8), (24, 0, 1), (8, 224, 1496)] [] [] = true := by
  decide +kernel

theorem okV2_10_1 :
    edgeOk2 (srcσ wkV2_10.S1 []) (vd 2).zjC (((vd 2).cs id).getD 0 qs) 27 wkV2_10.S1
      [(24, 0, 1), (8, 224, 1496)] = true := by
  decide +kernel

theorem okV2_11_0 :
    edgeOk2 (srcσ wkV2_11.S0 []) (((vd 2).cs id).getD 0 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_11.S0
      [] = true := by
  decide +kernel

theorem okV2_11_1 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 0 qs) wkV2_11.S1) (((vd 2).cs id).getD 0 qs) snV2_11_1 27 wkV2_11.S1 [] = true := by
  decide +kernel

theorem okCV2_11_1_0 :
    callOk2 (srcσ wkV2_11_1.S0 []) [] [] snV2_11_1 (((vd 2).cs id).getD 17 qs) 27 wkV2_11_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_11_2 :
    edgeOk2 (srcσ wkV2_11.S2 []) (((vd 2).cs id).getD 0 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_11.S2
      [] = true := by
  decide +kernel

theorem okV2_11_3 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 0 qs) wkV2_11.S3) (((vd 2).cs id).getD 0 qs) snV2_11_3 27 wkV2_11.S3 [] = true := by
  decide +kernel

theorem okCV2_11_3_0 :
    callOk2 (srcσ wkV2_11_3.S0 []) [] [] snV2_11_3 (((vd 2).cs id).getD 17 qs) 27 wkV2_11_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_11_4 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 0 qs) wkV2_11.S4) (((vd 2).cs id).getD 0 qs) snV2_11_4 27 wkV2_11.S4 [] = true := by
  decide +kernel

theorem okCV2_11_4_0 :
    callOk2 (srcσ wkV2_11_4.S0 []) [] [] snV2_11_4 (((vd 2).cs id).getD 2 qs) 27 wkV2_11_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_11_5 :
    edgeOk2 (srcσ wkV2_11.S5 [(229, (.reg .r15)), (229, (.lit (.load 22 0 8)))]) (((vd 2).cs id).getD 0 qs) (((vd 2).cs id).getD 20 qs) 26 wkV2_11.S5
      [] = true := by
  decide +kernel

theorem okV2_12_0 :
    edgeOk2 (srcσ wkV2_12.S0 []) (((vd 2).cs id).getD 1 qs) (((vd 2).cs id).getD 0 qs) 27 wkV2_12.S0
      [] = true := by
  decide +kernel

theorem okV2_13_0 :
    edgeOk2 (srcσ wkV2_13.S0 [(229, (.reg .r15)), (229, (.lit (.load 22 0 8)))]) (((vd 2).cs id).getD 2 qs) (((vd 2).cs id).getD 20 qs) 26 wkV2_13.S0
      [] = true := by
  decide +kernel

theorem okV2_14_2 :
    edgeOk2 (srcσ wkV2_14.S2 [(269, (.reg .r12)), (270, (.reg .r14)), (271, (.reg .rbx)), (268, (.lit (.lit 0))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) (((vd 2).cs id).getD 3 qs) (((vd 2).cs id).getD 6 qs) 27 wkV2_14.S2
      [(26, 0, 536), (8, 40, 64)] = true := by
  decide +kernel

theorem okV2_14_3 :
    edgeOk2 (srcσ wkV2_14.S3 [(268, (.lit (.lit 0)))]) (((vd 2).cs id).getD 3 qs) (((vd 2).cs id).getD 5 qs) 27 wkV2_14.S3
      [(8, 40, 64), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by
  decide +kernel

theorem okCV2_14_4 :
    callOk2 (srcσ wkV2_14.S4 []) [] [] (((vd 2).cs id).getD 3 qs) (((vd 2).cs id).getD 4 qs) 27 wkV2_14.S4
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_15_1 :
    edgeOk2 (srcσ wkV2_15.S1 [(269, (.reg .r12)), (270, (.reg .r14)), (271, (.reg .rbx)), (268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1)))))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) (((vd 2).cs id).getD 4 qs) (((vd 2).cs id).getD 6 qs) 27 wkV2_15.S1
      [(26, 0, 536), (8, 40, 64)] = true := by
  decide +kernel

theorem okV2_15_2 :
    edgeOk2 (srcσ wkV2_15.S2 [(268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1))))))]) (((vd 2).cs id).getD 4 qs) (((vd 2).cs id).getD 5 qs) 27 wkV2_15.S2
      [(8, 40, 64), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by
  decide +kernel

theorem okCV2_16_0 :
    callOk2 (srcσ wkV2_16.S0 []) [] [] (((vd 2).cs id).getD 5 qs) (((vd 2).cs id).getD 8 qs) 27 wkV2_16.S0
      [(9, 0, 8)] [(26, 0, 640)] [] = true := by
  decide +kernel

theorem okV2_17_0 :
    edgeOk2 (srcσ wkV2_17.S0 [(268, (.lit (.var 268)))]) (((vd 2).cs id).getD 6 qs) (((vd 2).cs id).getD 5 qs) 27 wkV2_17.S0
      [] = true := by
  decide +kernel

theorem okV2_17_1 :
    edgeOk2 (srcσ wkV2_17.S0 [(270, (.reg .r14)), (268, (.lit (.var 268)))]) (((vd 2).cs id).getD 6 qs) (((vd 2).cs id).getD 6 qs) 29 wkV2_17.S0
      [] = true := by
  decide +kernel

theorem okV2_17_2 :
    edgeOk2 (srcσ wkV2_17.S1 [(268, (.lit (.var 268)))]) (((vd 2).cs id).getD 6 qs) (((vd 2).cs id).getD 5 qs) 27 wkV2_17.S1
      [] = true := by
  decide +kernel

theorem okV2_17_3 :
    edgeOk2 (srcσ wkV2_17.S1 [(270, (.reg .r14)), (268, (.lit (.var 268)))]) (((vd 2).cs id).getD 6 qs) (((vd 2).cs id).getD 6 qs) 29 wkV2_17.S1
      [] = true := by
  decide +kernel

theorem okV2_17_4 :
    edgeOk2 (srcσ wkV2_17.S2 [(268, (.lit (.var 268)))]) (((vd 2).cs id).getD 6 qs) (((vd 2).cs id).getD 5 qs) 27 wkV2_17.S2
      [(28, 40, 44)] = true := by
  decide +kernel

theorem okV2_17_5 :
    edgeOk2 (srcσ wkV2_17.S2 [(270, (.reg .r14)), (268, (.lit (.var 268)))]) (((vd 2).cs id).getD 6 qs) (((vd 2).cs id).getD 6 qs) 29 wkV2_17.S2
      [(28, 40, 44)] = true := by
  decide +kernel

theorem okCV2_17_6 :
    callOk2 (srcσ wkV2_17.S3 []) [] [] (((vd 2).cs id).getD 6 qs) (((vd 2).cs id).getD 7 qs) 27 wkV2_17.S3
      [(9, 0, 8), (28, 40, 44)] [] [] = true := by
  decide +kernel

theorem okV2_18_0 :
    edgeOk2 (srcσ wkV2_18.S0 [(268, (.lit (.var 268)))]) (((vd 2).cs id).getD 7 qs) (((vd 2).cs id).getD 5 qs) 27 wkV2_18.S0
      [] = true := by
  decide +kernel

theorem okV2_18_1 :
    edgeOk2 (srcσ wkV2_18.S0 [(270, (.reg .r14)), (268, (.lit (.var 268))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.var 269) (.bin .add .W64 (.lit 24) (.var 270))) (.lit 24))))]) (((vd 2).cs id).getD 7 qs) (((vd 2).cs id).getD 6 qs) 27 wkV2_18.S0
      [] = true := by
  decide +kernel

theorem okV2_19_0 :
    edgeOk2 (srcσ wkV2_19.S0 [(274, (.reg .rax)), (268, (.lit (.var 268)))]) (((vd 2).cs id).getD 8 qs) (((vd 2).cs id).getD 9 qs) 27 wkV2_19.S0
      [] = true := by
  decide +kernel

theorem okV2_20_0 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S0) (((vd 2).cs id).getD 9 qs) snV2_20_0 27 wkV2_20.S0 [(26, 544, 548), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV2_20_0_0 :
    callOk2 (srcσ wkV2_20_0.S0 []) [] [] snV2_20_0 (((vd 2).cs id).getD 12 qs) 27 wkV2_20_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_20_2 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S2) (((vd 2).cs id).getD 9 qs) snV2_20_2 27 wkV2_20.S2 [(8, 464, 1448), (26, 552, 560), (26, 544, 548), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV2_20_2_0 :
    callOk2 (srcσ wkV2_20_2.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snV2_20_2 (((vd 2).cs id).getD 13 qs) 27 wkV2_20_2.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_20_3 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S3) (((vd 2).cs id).getD 9 qs) snV2_20_3 27 wkV2_20.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV2_20_3_0 :
    callOk2 (srcσ wkV2_20_3.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV2_20_3 (((vd 2).cs id).getD 16 qs) 27 wkV2_20_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_20_4 :
    edgeOk2 (srcσ wkV2_20.S4 []) (((vd 2).cs id).getD 9 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_20.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okV2_20_6 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S5) (((vd 2).cs id).getD 9 qs) snV2_20_6 27 wkV2_20.S5 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV2_20_6_0 :
    callOk2 (srcσ wkV2_20_6.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV2_20_6 (((vd 2).cs id).getD 15 qs) 27 wkV2_20_6.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_20_7 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S3) (((vd 2).cs id).getD 9 qs) snV2_20_7 27 wkV2_20.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV2_20_7_0 :
    callOk2 (srcσ wkV2_20_7.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV2_20_7 (((vd 2).cs id).getD 16 qs) 27 wkV2_20_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_20_8 :
    edgeOk2 (srcσ wkV2_20.S4 []) (((vd 2).cs id).getD 9 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_20.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okV2_20_10 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S6) (((vd 2).cs id).getD 9 qs) snV2_20_10 27 wkV2_20.S6 [(26, 256, 264)] = true := by
  decide +kernel

theorem okCV2_20_10_0 :
    callOk2 (srcσ wkV2_20_10.S0 []) [] [] snV2_20_10 (((vd 2).cs id).getD 11 qs) 27 wkV2_20_10.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

theorem okV2_20_11 :
    edgeOk2 (srcσ wkV2_20.S7 [(275, (.reg .rax)), (268, (.lit (.var 268)))]) (((vd 2).cs id).getD 9 qs) (((vd 2).cs id).getD 10 qs) 27 wkV2_20.S7
      [(26, 256, 264)] = true := by
  decide +kernel

theorem okV2_20_12 :
    edgeOk2 (srcσ wkV2_20.S8 [(274, (.reg .rax)), (268, (.lit (.var 268)))]) (((vd 2).cs id).getD 9 qs) (((vd 2).cs id).getD 9 qs) 27 wkV2_20.S8
      [] = true := by
  decide +kernel

theorem rspV2_2_S0 : wkV2_2.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_4_S0 : wkV2_4.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_4_S1 : wkV2_4.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_14_S0 : wkV2_14.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_14_S1 : wkV2_14.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_15_S0 : wkV2_15.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_15_S3 : wkV2_15.S3.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_20_S1 : wkV2_20.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_20_S4 : wkV2_20.S4.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkV2_0_0 : edgeQK (snapσ (tl 2) wkV2_0.S0) (tl 2) snV2_0_0 26 [(8, 96, 2320)] = true := by decide +kernel
theorem qkV2_0_3 : edgeQK (snapσ (tl 2) wkV2_0.S3) (tl 2) snV2_0_3 26 [(8, 368, 2144)] = true := by decide +kernel
theorem qkV2_11_1 : edgeQK (snapσ (((vd 2).cs id).getD 0 qs) wkV2_11.S1) (((vd 2).cs id).getD 0 qs) snV2_11_1 27 [] = true := by decide +kernel
theorem qkV2_11_3 : edgeQK (snapσ (((vd 2).cs id).getD 0 qs) wkV2_11.S3) (((vd 2).cs id).getD 0 qs) snV2_11_3 27 [] = true := by decide +kernel
theorem qkV2_11_4 : edgeQK (snapσ (((vd 2).cs id).getD 0 qs) wkV2_11.S4) (((vd 2).cs id).getD 0 qs) snV2_11_4 27 [] = true := by decide +kernel

end

/-! ## The `Pool`-writing edges, each checked by `edgeW` (`q_leafPool`) -/

public section

theorem pwV2_14_3 : edgeW (srcσ wkV2_14.S3 [(268, (.lit (.lit 0)))]) (((vd 2).cs id).getD 3 qs) (((vd 2).cs id).getD 5 qs) 27 [(8, 40, 64), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel
theorem pwV2_15_2 : edgeW (srcσ wkV2_15.S2 [(268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1))))))]) (((vd 2).cs id).getD 4 qs) (((vd 2).cs id).getD 5 qs) 27 [(8, 40, 64), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel
theorem pwV2_20_0 : edgeW (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S0) (((vd 2).cs id).getD 9 qs) snV2_20_0 27 [(26, 544, 548), (26, 256, 264)] = true := by decide +kernel
theorem pwV2_20_2 : edgeW (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S2) (((vd 2).cs id).getD 9 qs) snV2_20_2 27 [(8, 464, 1448), (26, 552, 560), (26, 544, 548), (26, 256, 264)] = true := by decide +kernel
theorem pwV2_20_3 : edgeW (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S3) (((vd 2).cs id).getD 9 qs) snV2_20_3 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV2_20_4 : edgeW (srcσ wkV2_20.S4 []) (((vd 2).cs id).getD 9 qs) (((vd 2).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV2_20_6 : edgeW (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S5) (((vd 2).cs id).getD 9 qs) snV2_20_6 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV2_20_7 : edgeW (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S3) (((vd 2).cs id).getD 9 qs) snV2_20_7 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV2_20_8 : edgeW (srcσ wkV2_20.S4 []) (((vd 2).cs id).getD 9 qs) (((vd 2).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV2_20_10 : edgeW (snapσ (((vd 2).cs id).getD 9 qs) wkV2_20.S6) (((vd 2).cs id).getD 9 qs) snV2_20_10 27 [(26, 256, 264)] = true := by decide +kernel
theorem pwV2_20_11 : edgeW (srcσ wkV2_20.S7 [(275, (.reg .rax)), (268, (.lit (.var 268)))]) (((vd 2).cs id).getD 9 qs) (((vd 2).cs id).getD 10 qs) 27 [(26, 256, 264)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
