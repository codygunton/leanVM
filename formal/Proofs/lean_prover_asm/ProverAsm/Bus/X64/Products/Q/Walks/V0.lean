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
# `gkr::prove_products_with`: `Q`'s walks, `vertical::message` of tree 0 and its dispatch

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkV0_0 := run code jumpTargets (stops ++ calls) (tl 0).i (tl 0).S
@[expose] public section

def snV0_0_0 : Cut2 := snap (tl 0) wkV0_0.S0 3282

end

sym_walk wkV0_0_0 := run code jumpTargets stops snV0_0_0.i snV0_0_0.S
@[expose] public section

def snV0_0_3 : Cut2 := snap (tl 0) wkV0_0.S3 4893

end

sym_walk wkV0_0_3 := run code jumpTargets stops snV0_0_3.i snV0_0_3.S
sym_walk wkV0_1 := run code jumpTargets stops (tn 0).i (tn 0).S
sym_walk wkV0_2 := run code jumpTargets stops (vt 0).i (vt 0).S
sym_walk wkV0_3 := run code jumpTargets stops (vti 0).i (vti 0).S
sym_walk wkV0_4 := run code jumpTargets stops (vpm 0).i (vpm 0).S
sym_walk wkV0_5 := run code jumpTargets stops (vs 0 3321).i (vs 0 3321).S
sym_walk wkV0_6 := run code jumpTargets stops (vs 0 3327).i (vs 0 3327).S
sym_walk wkV0_7 := run code jumpTargets stops (vd 0).zC.i (vd 0).zC.S
sym_walk wkV0_8 := run code jumpTargets stops (vd 0).z4C.i (vd 0).z4C.S
sym_walk wkV0_9 := run code jumpTargets stops (vd 0).z1C.i (vd 0).z1C.S
sym_walk wkV0_10 := run code jumpTargets stops (vd 0).zjC.i (vd 0).zjC.S
sym_walk wkV0_11 := run code jumpTargets (stops ++ calls) (((vd 0).cs id).getD 0 qs).i (((vd 0).cs id).getD 0 qs).S
@[expose] public section

def snV0_11_1 : Cut2 := snap (((vd 0).cs id).getD 0 qs) wkV0_11.S1 3650

end

sym_walk wkV0_11_1 := run code jumpTargets stops snV0_11_1.i snV0_11_1.S
@[expose] public section

def snV0_11_3 : Cut2 := snap (((vd 0).cs id).getD 0 qs) wkV0_11.S3 3650

end

sym_walk wkV0_11_3 := run code jumpTargets stops snV0_11_3.i snV0_11_3.S
@[expose] public section

def snV0_11_4 : Cut2 := snap (((vd 0).cs id).getD 0 qs) wkV0_11.S4 4907

end

sym_walk wkV0_11_4 := run code jumpTargets stops snV0_11_4.i snV0_11_4.S
sym_walk wkV0_12 := run code jumpTargets stops (((vd 0).cs id).getD 1 qs).i (((vd 0).cs id).getD 1 qs).S
sym_walk wkV0_13 := run code jumpTargets stops (((vd 0).cs id).getD 2 qs).i (((vd 0).cs id).getD 2 qs).S
sym_walk wkV0_14 := run code jumpTargets stops (((vd 0).cs id).getD 3 qs).i (((vd 0).cs id).getD 3 qs).S
sym_walk wkV0_15 := run code jumpTargets stops (((vd 0).cs id).getD 4 qs).i (((vd 0).cs id).getD 4 qs).S
sym_walk wkV0_16 := run code jumpTargets stops (((vd 0).cs id).getD 5 qs).i (((vd 0).cs id).getD 5 qs).S
sym_walk wkV0_17 := run code jumpTargets stops (((vd 0).cs id).getD 6 qs).i (((vd 0).cs id).getD 6 qs).S
sym_walk wkV0_18 := run code jumpTargets stops (((vd 0).cs id).getD 7 qs).i (((vd 0).cs id).getD 7 qs).S
sym_walk wkV0_19 := run code jumpTargets stops (((vd 0).cs id).getD 8 qs).i (((vd 0).cs id).getD 8 qs).S
sym_walk wkV0_20 := run code jumpTargets (stops ++ calls) (((vd 0).cs id).getD 9 qs).i (((vd 0).cs id).getD 9 qs).S
@[expose] public section

def snV0_20_0 : Cut2 := snap (((vd 0).cs id).getD 9 qs) wkV0_20.S0 4952

end

sym_walk wkV0_20_0 := run code jumpTargets stops snV0_20_0.i snV0_20_0.S
@[expose] public section

def snV0_20_2 : Cut2 := snap (((vd 0).cs id).getD 9 qs) wkV0_20.S2 5030

end

sym_walk wkV0_20_2 := run code jumpTargets stops snV0_20_2.i snV0_20_2.S
@[expose] public section

def snV0_20_3 : Cut2 := snap (((vd 0).cs id).getD 9 qs) wkV0_20.S3 4993

end

sym_walk wkV0_20_3 := run code jumpTargets stops snV0_20_3.i snV0_20_3.S
@[expose] public section

def snV0_20_6 : Cut2 := snap (((vd 0).cs id).getD 9 qs) wkV0_20.S5 5040

end

sym_walk wkV0_20_6 := run code jumpTargets stops snV0_20_6.i snV0_20_6.S
@[expose] public section

def snV0_20_7 : Cut2 := snap (((vd 0).cs id).getD 9 qs) wkV0_20.S3 4993

end

sym_walk wkV0_20_7 := run code jumpTargets stops snV0_20_7.i snV0_20_7.S
@[expose] public section

def snV0_20_10 : Cut2 := snap (((vd 0).cs id).getD 9 qs) wkV0_20.S6 4946

end

sym_walk wkV0_20_10 := run code jumpTargets stops snV0_20_10.i snV0_20_10.S
sym_walk wkV0_21 := run code jumpTargets (stops ++ calls) (((vd 0).cs id).getD 10 qs).i (((vd 0).cs id).getD 10 qs).S
@[expose] public section

def snV0_21_1 : Cut2 := snap (((vd 0).cs id).getD 10 qs) wkV0_21.S1 4952

end

sym_walk wkV0_21_1 := run code jumpTargets stops snV0_21_1.i snV0_21_1.S
@[expose] public section

def snV0_21_3 : Cut2 := snap (((vd 0).cs id).getD 10 qs) wkV0_21.S3 5030

end

sym_walk wkV0_21_3 := run code jumpTargets stops snV0_21_3.i snV0_21_3.S
@[expose] public section

def snV0_21_4 : Cut2 := snap (((vd 0).cs id).getD 10 qs) wkV0_21.S4 4993

end

sym_walk wkV0_21_4 := run code jumpTargets stops snV0_21_4.i snV0_21_4.S
@[expose] public section

def snV0_21_7 : Cut2 := snap (((vd 0).cs id).getD 10 qs) wkV0_21.S6 5040

end

sym_walk wkV0_21_7 := run code jumpTargets stops snV0_21_7.i snV0_21_7.S
@[expose] public section

def snV0_21_8 : Cut2 := snap (((vd 0).cs id).getD 10 qs) wkV0_21.S4 4993

end

sym_walk wkV0_21_8 := run code jumpTargets stops snV0_21_8.i snV0_21_8.S
@[expose] public section

def snV0_21_11 : Cut2 := snap (((vd 0).cs id).getD 10 qs) wkV0_21.S7 4946

end

sym_walk wkV0_21_11 := run code jumpTargets stops snV0_21_11.i snV0_21_11.S
sym_walk wkV0_22 := run code jumpTargets (stops ++ calls) (((vd 0).cs id).getD 11 qs).i (((vd 0).cs id).getD 11 qs).S
@[expose] public section

def snV0_22_1 : Cut2 := snap (((vd 0).cs id).getD 11 qs) wkV0_22.S1 5030

end

sym_walk wkV0_22_1 := run code jumpTargets stops snV0_22_1.i snV0_22_1.S
@[expose] public section

def snV0_22_2 : Cut2 := snap (((vd 0).cs id).getD 11 qs) wkV0_22.S2 4980

end

sym_walk wkV0_22_2 := run code jumpTargets stops snV0_22_2.i snV0_22_2.S
@[expose] public section

def snV0_22_3 : Cut2 := snap (((vd 0).cs id).getD 11 qs) wkV0_22.S3 4993

end

sym_walk wkV0_22_3 := run code jumpTargets stops snV0_22_3.i snV0_22_3.S
@[expose] public section

def snV0_22_6 : Cut2 := snap (((vd 0).cs id).getD 11 qs) wkV0_22.S5 5040

end

sym_walk wkV0_22_6 := run code jumpTargets stops snV0_22_6.i snV0_22_6.S
@[expose] public section

def snV0_22_7 : Cut2 := snap (((vd 0).cs id).getD 11 qs) wkV0_22.S3 4993

end

sym_walk wkV0_22_7 := run code jumpTargets stops snV0_22_7.i snV0_22_7.S
@[expose] public section

def snV0_22_10 : Cut2 := snap (((vd 0).cs id).getD 11 qs) wkV0_22.S6 4952

end

sym_walk wkV0_22_10 := run code jumpTargets stops snV0_22_10.i snV0_22_10.S
sym_walk wkV0_23 := run code jumpTargets (stops ++ calls) (((vd 0).cs id).getD 12 qs).i (((vd 0).cs id).getD 12 qs).S
@[expose] public section

def snV0_23_0 : Cut2 := snap (((vd 0).cs id).getD 12 qs) wkV0_23.S0 4980

end

sym_walk wkV0_23_0 := run code jumpTargets stops snV0_23_0.i snV0_23_0.S
@[expose] public section

def snV0_23_1 : Cut2 := snap (((vd 0).cs id).getD 12 qs) wkV0_23.S1 4993

end

sym_walk wkV0_23_1 := run code jumpTargets stops snV0_23_1.i snV0_23_1.S
@[expose] public section

def snV0_23_4 : Cut2 := snap (((vd 0).cs id).getD 12 qs) wkV0_23.S3 5040

end

sym_walk wkV0_23_4 := run code jumpTargets stops snV0_23_4.i snV0_23_4.S
@[expose] public section

def snV0_23_5 : Cut2 := snap (((vd 0).cs id).getD 12 qs) wkV0_23.S1 4993

end

sym_walk wkV0_23_5 := run code jumpTargets stops snV0_23_5.i snV0_23_5.S
@[expose] public section

def snV0_23_8 : Cut2 := snap (((vd 0).cs id).getD 12 qs) wkV0_23.S4 5030

end

sym_walk wkV0_23_8 := run code jumpTargets stops snV0_23_8.i snV0_23_8.S
@[expose] public section

def snV0_23_9 : Cut2 := snap (((vd 0).cs id).getD 12 qs) wkV0_23.S0 4980

end

sym_walk wkV0_23_9 := run code jumpTargets stops snV0_23_9.i snV0_23_9.S
@[expose] public section

def snV0_23_10 : Cut2 := snap (((vd 0).cs id).getD 12 qs) wkV0_23.S1 4993

end

sym_walk wkV0_23_10 := run code jumpTargets stops snV0_23_10.i snV0_23_10.S
@[expose] public section

def snV0_23_13 : Cut2 := snap (((vd 0).cs id).getD 12 qs) wkV0_23.S3 5040

end

sym_walk wkV0_23_13 := run code jumpTargets stops snV0_23_13.i snV0_23_13.S
@[expose] public section

def snV0_23_14 : Cut2 := snap (((vd 0).cs id).getD 12 qs) wkV0_23.S1 4993

end

sym_walk wkV0_23_14 := run code jumpTargets stops snV0_23_14.i snV0_23_14.S
sym_walk wkV0_24 := run code jumpTargets (stops ++ calls) (((vd 0).cs id).getD 13 qs).i (((vd 0).cs id).getD 13 qs).S
@[expose] public section

def snV0_24_0 : Cut2 := snap (((vd 0).cs id).getD 13 qs) wkV0_24.S0 4980

end

sym_walk wkV0_24_0 := run code jumpTargets stops snV0_24_0.i snV0_24_0.S
@[expose] public section

def snV0_24_1 : Cut2 := snap (((vd 0).cs id).getD 13 qs) wkV0_24.S1 4993

end

sym_walk wkV0_24_1 := run code jumpTargets stops snV0_24_1.i snV0_24_1.S
@[expose] public section

def snV0_24_4 : Cut2 := snap (((vd 0).cs id).getD 13 qs) wkV0_24.S3 5040

end

sym_walk wkV0_24_4 := run code jumpTargets stops snV0_24_4.i snV0_24_4.S
@[expose] public section

def snV0_24_5 : Cut2 := snap (((vd 0).cs id).getD 13 qs) wkV0_24.S1 4993

end

sym_walk wkV0_24_5 := run code jumpTargets stops snV0_24_5.i snV0_24_5.S
@[expose] public section

def snV0_24_8 : Cut2 := snap (((vd 0).cs id).getD 13 qs) wkV0_24.S4 4980

end

sym_walk wkV0_24_8 := run code jumpTargets stops snV0_24_8.i snV0_24_8.S
@[expose] public section

def snV0_24_9 : Cut2 := snap (((vd 0).cs id).getD 13 qs) wkV0_24.S5 4993

end

sym_walk wkV0_24_9 := run code jumpTargets stops snV0_24_9.i snV0_24_9.S
@[expose] public section

def snV0_24_12 : Cut2 := snap (((vd 0).cs id).getD 13 qs) wkV0_24.S7 5040

end

sym_walk wkV0_24_12 := run code jumpTargets stops snV0_24_12.i snV0_24_12.S
@[expose] public section

def snV0_24_13 : Cut2 := snap (((vd 0).cs id).getD 13 qs) wkV0_24.S5 4993

end

sym_walk wkV0_24_13 := run code jumpTargets stops snV0_24_13.i snV0_24_13.S
sym_walk wkV0_25 := run code jumpTargets (stops ++ calls) (((vd 0).cs id).getD 14 qs).i (((vd 0).cs id).getD 14 qs).S
@[expose] public section

def snV0_25_0 : Cut2 := snap (((vd 0).cs id).getD 14 qs) wkV0_25.S0 5040

end

sym_walk wkV0_25_0 := run code jumpTargets stops snV0_25_0.i snV0_25_0.S
@[expose] public section

def snV0_25_1 : Cut2 := snap (((vd 0).cs id).getD 14 qs) wkV0_25.S1 4993

end

sym_walk wkV0_25_1 := run code jumpTargets stops snV0_25_1.i snV0_25_1.S
@[expose] public section

def snV0_25_4 : Cut2 := snap (((vd 0).cs id).getD 14 qs) wkV0_25.S1 4993

end

sym_walk wkV0_25_4 := run code jumpTargets stops snV0_25_4.i snV0_25_4.S
sym_walk wkV0_26 := run code jumpTargets stops (((vd 0).cs id).getD 15 qs).i (((vd 0).cs id).getD 15 qs).S
sym_walk wkV0_27 := run code jumpTargets stops (((vd 0).cs id).getD 16 qs).i (((vd 0).cs id).getD 16 qs).S
sym_walk wkV0_28 := run code jumpTargets stops (((vd 0).cs id).getD 17 qs).i (((vd 0).cs id).getD 17 qs).S
sym_walk wkV0_29 := run code jumpTargets stops (((vd 0).cs id).getD 18 qs).i (((vd 0).cs id).getD 18 qs).S
sym_walk wkV0_30 := run code jumpTargets stops (((vd 0).cs id).getD 19 qs).i (((vd 0).cs id).getD 19 qs).S
sym_walk wkV0_31 := run code jumpTargets (stops ++ calls) (((vd 0).cs id).getD 20 qs).i (((vd 0).cs id).getD 20 qs).S
@[expose] public section

def snV0_31_0 : Cut2 := snap (((vd 0).cs id).getD 20 qs) wkV0_31.S0 4919

end

sym_walk wkV0_31_0 := run code jumpTargets stops snV0_31_0.i snV0_31_0.S
@[expose] public section

def snV0_31_5 : Cut2 := snap (((vd 0).cs id).getD 20 qs) wkV0_31.S5 4912

end

sym_walk wkV0_31_5 := run code jumpTargets stops snV0_31_5.i snV0_31_5.S

public section

theorem okV0_0_0 :
    edgeOk2 (snapσ (tl 0) wkV0_0.S0) (tl 0) snV0_0_0 26 wkV0_0.S0 [(8, 96, 2320)] = true := by
  decide +kernel

theorem okCV0_0_0_0 :
    callOk2 (srcσ wkV0_0_0.S0 []) [] [(8, 992, 242), (8, 1000, 243), (8, 1008, 244)] snV0_0_0 (sc 0 3283) 26 wkV0_0_0.S0
      [(9, 0, 8)] [(8, 992, 1016)] [] = true := by
  decide +kernel

theorem okV0_0_1 :
    edgeOk2 (srcσ wkV0_0.S1 []) (tl 0) (tn 0) 26 wkV0_0.S1
      [(8, 368, 2384)] = true := by
  decide +kernel

theorem okV0_0_2 :
    edgeOk2 (srcσ wkV0_0.S2 [(241, (.reg .rbx)), (257, (.reg .r12))]) (tl 0) (vs 0 3321) 26 wkV0_0.S2
      [(8, 368, 2384)] = true := by
  decide +kernel

theorem okV0_0_3 :
    edgeOk2 (snapσ (tl 0) wkV0_0.S3) (tl 0) snV0_0_3 26 wkV0_0.S3 [(8, 368, 2144)] = true := by
  decide +kernel

theorem okCV0_0_3_0 :
    callOk2 (srcσ wkV0_0_3.S0 [(257, (.reg .r12))]) [] [] snV0_0_3 (vti 0) 26 wkV0_0_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_0_4 :
    edgeOk2 (srcσ wkV0_0.S3 [(257, (.reg .r12))]) (tl 0) (vt 0) 26 wkV0_0.S3
      [(8, 368, 2144)] = true := by
  decide +kernel

theorem okV0_1_0 :
    edgeOk2 (srcσ wkV0_1.S0 []) (tn 0) (tl 1) 26 wkV0_1.S0
      [(8, 672, 768)] = true := by
  decide +kernel

theorem okV0_2_1 :
    edgeOk2 (srcσ wkV0_2.S1 [(645, (.reg .r8)), (258, (.reg .r14)), (259, (.reg .rbx)), (261, (.word 96)), (260, (.word 128)), (229, (.lit (.var 229)))]) (vt 0) (vd 0).zC 26 wkV0_2.S1
      [(8, 96, 136)] = true := by
  decide +kernel

theorem okCV0_2_2 :
    callOk2 (srcσ wkV0_2.S2 [(258, (.reg .r14)), (259, (.reg .rbx)), (260, (.lit (.load 21 0 8)))]) [(.rax, 251)] [(8, 1472, 645)] (vt 0) (vpm 0) 26 wkV0_2.S2
      [(9, 0, 8), (8, 128, 1480)] [(8, 1472, 1480)] [] = true := by
  decide +kernel

theorem okV0_3_0 :
    edgeOk2 (srcσ wkV0_3.S0 []) (vti 0) (vt 0) 26 wkV0_3.S0
      [] = true := by
  decide +kernel

theorem okV0_4_2 :
    edgeOk2 (srcσ wkV0_4.S1 [(261, (.word 96)), (229, (.lit (.var 229)))]) (vpm 0) (vd 0).zC 26 wkV0_4.S1
      [(8, 96, 104)] = true := by
  decide +kernel

theorem okCV0_5_0 :
    callOk2 (srcσ wkV0_5.S0 []) [] [] (vs 0 3321) (vs 0 3327) 26 wkV0_5.S0
      [(9, 0, 8)] [(8, 1472, 1568)] [] = true := by
  decide +kernel

theorem okV0_6_0 :
    edgeOk2 (srcσ wkV0_6.S0 [(241, (.reg .rbx))]) (vs 0 3327) (vs 0 3321) 26 wkV0_6.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okV0_6_1 :
    edgeOk2 (srcσ wkV0_6.S0 []) (vs 0 3327) (tn 0) 26 wkV0_6.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okV0_7_0 :
    edgeOk2 (srcσ wkV0_7.S0 []) (vd 0).zC (vd 0).zjC 27 wkV0_7.S0
      [] = true := by
  decide +kernel

theorem okV0_7_1 :
    edgeOk2 (srcσ wkV0_7.S1 [(646, (.reg .rcx)), (647, (.reg .rdx)), (648, (.reg .rax)), (649, (.lit (.bin .sub .W64 (.bin .add .W64 (.var 645) (.lit 384)) (.lit 384))))]) (vd 0).zC (vd 0).z4C 27 wkV0_7.S1
      [] = true := by
  decide +kernel

theorem okV0_7_2 :
    edgeOk2 (srcσ wkV0_7.S2 [(650, (.reg .rcx)), (651, (.reg .rdx)), (648, (.reg .rax)), (649, (.lit (.bin .add .W64 (.var 645) (.lit 0))))]) (vd 0).zC (vd 0).z1C 27 wkV0_7.S2
      [] = true := by
  decide +kernel

theorem okV0_8_0 :
    edgeOk2 (srcσ wkV0_8.S0 [(646, (.reg .rcx)), (649, (.lit (.bin .sub .W64 (.ptr 27 896) (.lit 384))))]) (vd 0).z4C (vd 0).z4C 27 wkV0_8.S0
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okV0_8_1 :
    edgeOk2 (srcσ wkV0_8.S1 []) (vd 0).z4C (vd 0).zjC 27 wkV0_8.S1
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okV0_8_2 :
    edgeOk2 (srcσ wkV0_8.S2 [(650, (.reg .rcx)), (651, (.reg .rdx)), (648, (.reg .rax))]) (vd 0).z4C (vd 0).z1C 28 wkV0_8.S2
      [(27, 0, 392)] = true := by
  decide +kernel

theorem okV0_9_0 :
    edgeOk2 (srcσ wkV0_9.S0 [(651, (.reg .rdx))]) (vd 0).z1C (vd 0).z1C 28 wkV0_9.S0
      [(27, 0, 8)] = true := by
  decide +kernel

theorem okV0_9_1 :
    edgeOk2 (srcσ wkV0_9.S0 []) (vd 0).z1C (vd 0).zjC 27 wkV0_9.S0
      [(27, 0, 8)] = true := by
  decide +kernel

theorem okCV0_10_0 :
    callOk2 (srcσ wkV0_10.S0 []) [] [] (vd 0).zjC (((vd 0).cs id).getD 1 qs) 27 wkV0_10.S0
      [(9, 0, 8), (24, 0, 1), (8, 224, 1496)] [] [] = true := by
  decide +kernel

theorem okV0_10_1 :
    edgeOk2 (srcσ wkV0_10.S1 []) (vd 0).zjC (((vd 0).cs id).getD 0 qs) 27 wkV0_10.S1
      [(24, 0, 1), (8, 224, 1496)] = true := by
  decide +kernel

theorem okV0_11_0 :
    edgeOk2 (srcσ wkV0_11.S0 []) (((vd 0).cs id).getD 0 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_11.S0
      [] = true := by
  decide +kernel

theorem okV0_11_1 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 0 qs) wkV0_11.S1) (((vd 0).cs id).getD 0 qs) snV0_11_1 27 wkV0_11.S1 [] = true := by
  decide +kernel

theorem okCV0_11_1_0 :
    callOk2 (srcσ wkV0_11_1.S0 []) [] [] snV0_11_1 (((vd 0).cs id).getD 17 qs) 27 wkV0_11_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_11_2 :
    edgeOk2 (srcσ wkV0_11.S2 []) (((vd 0).cs id).getD 0 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_11.S2
      [] = true := by
  decide +kernel

theorem okV0_11_3 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 0 qs) wkV0_11.S3) (((vd 0).cs id).getD 0 qs) snV0_11_3 27 wkV0_11.S3 [] = true := by
  decide +kernel

theorem okCV0_11_3_0 :
    callOk2 (srcσ wkV0_11_3.S0 []) [] [] snV0_11_3 (((vd 0).cs id).getD 17 qs) 27 wkV0_11_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_11_4 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 0 qs) wkV0_11.S4) (((vd 0).cs id).getD 0 qs) snV0_11_4 27 wkV0_11.S4 [] = true := by
  decide +kernel

theorem okCV0_11_4_0 :
    callOk2 (srcσ wkV0_11_4.S0 []) [] [] snV0_11_4 (((vd 0).cs id).getD 2 qs) 27 wkV0_11_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_11_5 :
    edgeOk2 (srcσ wkV0_11.S5 [(229, (.reg .r15)), (229, (.lit (.load 22 0 8)))]) (((vd 0).cs id).getD 0 qs) (((vd 0).cs id).getD 20 qs) 26 wkV0_11.S5
      [] = true := by
  decide +kernel

theorem okV0_12_0 :
    edgeOk2 (srcσ wkV0_12.S0 []) (((vd 0).cs id).getD 1 qs) (((vd 0).cs id).getD 0 qs) 27 wkV0_12.S0
      [] = true := by
  decide +kernel

theorem okV0_13_0 :
    edgeOk2 (srcσ wkV0_13.S0 [(229, (.reg .r15)), (229, (.lit (.load 22 0 8)))]) (((vd 0).cs id).getD 2 qs) (((vd 0).cs id).getD 20 qs) 26 wkV0_13.S0
      [] = true := by
  decide +kernel

theorem okV0_14_2 :
    edgeOk2 (srcσ wkV0_14.S2 [(269, (.reg .r12)), (270, (.reg .r14)), (271, (.reg .rbx)), (268, (.lit (.lit 0))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) (((vd 0).cs id).getD 3 qs) (((vd 0).cs id).getD 6 qs) 27 wkV0_14.S2
      [(26, 0, 536), (8, 40, 64)] = true := by
  decide +kernel

theorem okV0_14_3 :
    edgeOk2 (srcσ wkV0_14.S3 [(268, (.lit (.lit 0)))]) (((vd 0).cs id).getD 3 qs) (((vd 0).cs id).getD 5 qs) 27 wkV0_14.S3
      [(8, 40, 64), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by
  decide +kernel

theorem okCV0_14_4 :
    callOk2 (srcσ wkV0_14.S4 []) [] [] (((vd 0).cs id).getD 3 qs) (((vd 0).cs id).getD 4 qs) 27 wkV0_14.S4
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_15_1 :
    edgeOk2 (srcσ wkV0_15.S1 [(269, (.reg .r12)), (270, (.reg .r14)), (271, (.reg .rbx)), (268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1)))))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) (((vd 0).cs id).getD 4 qs) (((vd 0).cs id).getD 6 qs) 27 wkV0_15.S1
      [(26, 0, 536), (8, 40, 64)] = true := by
  decide +kernel

theorem okV0_15_2 :
    edgeOk2 (srcσ wkV0_15.S2 [(268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1))))))]) (((vd 0).cs id).getD 4 qs) (((vd 0).cs id).getD 5 qs) 27 wkV0_15.S2
      [(8, 40, 64), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by
  decide +kernel

theorem okCV0_16_0 :
    callOk2 (srcσ wkV0_16.S0 []) [] [] (((vd 0).cs id).getD 5 qs) (((vd 0).cs id).getD 8 qs) 27 wkV0_16.S0
      [(9, 0, 8)] [(26, 0, 640)] [] = true := by
  decide +kernel

theorem okV0_17_0 :
    edgeOk2 (srcσ wkV0_17.S0 [(268, (.lit (.var 268)))]) (((vd 0).cs id).getD 6 qs) (((vd 0).cs id).getD 5 qs) 27 wkV0_17.S0
      [] = true := by
  decide +kernel

theorem okV0_17_1 :
    edgeOk2 (srcσ wkV0_17.S0 [(270, (.reg .r14)), (268, (.lit (.var 268)))]) (((vd 0).cs id).getD 6 qs) (((vd 0).cs id).getD 6 qs) 29 wkV0_17.S0
      [] = true := by
  decide +kernel

theorem okV0_17_2 :
    edgeOk2 (srcσ wkV0_17.S1 [(268, (.lit (.var 268)))]) (((vd 0).cs id).getD 6 qs) (((vd 0).cs id).getD 5 qs) 27 wkV0_17.S1
      [] = true := by
  decide +kernel

theorem okV0_17_3 :
    edgeOk2 (srcσ wkV0_17.S1 [(270, (.reg .r14)), (268, (.lit (.var 268)))]) (((vd 0).cs id).getD 6 qs) (((vd 0).cs id).getD 6 qs) 29 wkV0_17.S1
      [] = true := by
  decide +kernel

theorem okV0_17_4 :
    edgeOk2 (srcσ wkV0_17.S2 [(268, (.lit (.var 268)))]) (((vd 0).cs id).getD 6 qs) (((vd 0).cs id).getD 5 qs) 27 wkV0_17.S2
      [(28, 40, 44)] = true := by
  decide +kernel

theorem okV0_17_5 :
    edgeOk2 (srcσ wkV0_17.S2 [(270, (.reg .r14)), (268, (.lit (.var 268)))]) (((vd 0).cs id).getD 6 qs) (((vd 0).cs id).getD 6 qs) 29 wkV0_17.S2
      [(28, 40, 44)] = true := by
  decide +kernel

theorem okCV0_17_6 :
    callOk2 (srcσ wkV0_17.S3 []) [] [] (((vd 0).cs id).getD 6 qs) (((vd 0).cs id).getD 7 qs) 27 wkV0_17.S3
      [(9, 0, 8), (28, 40, 44)] [] [] = true := by
  decide +kernel

theorem okV0_18_0 :
    edgeOk2 (srcσ wkV0_18.S0 [(268, (.lit (.var 268)))]) (((vd 0).cs id).getD 7 qs) (((vd 0).cs id).getD 5 qs) 27 wkV0_18.S0
      [] = true := by
  decide +kernel

theorem okV0_18_1 :
    edgeOk2 (srcσ wkV0_18.S0 [(270, (.reg .r14)), (268, (.lit (.var 268))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.var 269) (.bin .add .W64 (.lit 24) (.var 270))) (.lit 24))))]) (((vd 0).cs id).getD 7 qs) (((vd 0).cs id).getD 6 qs) 27 wkV0_18.S0
      [] = true := by
  decide +kernel

theorem okV0_19_0 :
    edgeOk2 (srcσ wkV0_19.S0 [(274, (.reg .rax)), (268, (.lit (.var 268)))]) (((vd 0).cs id).getD 8 qs) (((vd 0).cs id).getD 9 qs) 27 wkV0_19.S0
      [] = true := by
  decide +kernel

theorem okV0_20_0 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S0) (((vd 0).cs id).getD 9 qs) snV0_20_0 27 wkV0_20.S0 [(26, 544, 548), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV0_20_0_0 :
    callOk2 (srcσ wkV0_20_0.S0 []) [] [] snV0_20_0 (((vd 0).cs id).getD 12 qs) 27 wkV0_20_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_20_2 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S2) (((vd 0).cs id).getD 9 qs) snV0_20_2 27 wkV0_20.S2 [(8, 464, 1448), (26, 552, 560), (26, 544, 548), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV0_20_2_0 :
    callOk2 (srcσ wkV0_20_2.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snV0_20_2 (((vd 0).cs id).getD 13 qs) 27 wkV0_20_2.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_20_3 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S3) (((vd 0).cs id).getD 9 qs) snV0_20_3 27 wkV0_20.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV0_20_3_0 :
    callOk2 (srcσ wkV0_20_3.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_20_3 (((vd 0).cs id).getD 16 qs) 27 wkV0_20_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_20_4 :
    edgeOk2 (srcσ wkV0_20.S4 []) (((vd 0).cs id).getD 9 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_20.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okV0_20_6 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S5) (((vd 0).cs id).getD 9 qs) snV0_20_6 27 wkV0_20.S5 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV0_20_6_0 :
    callOk2 (srcσ wkV0_20_6.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV0_20_6 (((vd 0).cs id).getD 15 qs) 27 wkV0_20_6.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_20_7 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S3) (((vd 0).cs id).getD 9 qs) snV0_20_7 27 wkV0_20.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCV0_20_7_0 :
    callOk2 (srcσ wkV0_20_7.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_20_7 (((vd 0).cs id).getD 16 qs) 27 wkV0_20_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_20_8 :
    edgeOk2 (srcσ wkV0_20.S4 []) (((vd 0).cs id).getD 9 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_20.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okV0_20_10 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S6) (((vd 0).cs id).getD 9 qs) snV0_20_10 27 wkV0_20.S6 [(26, 256, 264)] = true := by
  decide +kernel

theorem okCV0_20_10_0 :
    callOk2 (srcσ wkV0_20_10.S0 []) [] [] snV0_20_10 (((vd 0).cs id).getD 11 qs) 27 wkV0_20_10.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

theorem okV0_20_11 :
    edgeOk2 (srcσ wkV0_20.S7 [(275, (.reg .rax)), (268, (.lit (.var 268)))]) (((vd 0).cs id).getD 9 qs) (((vd 0).cs id).getD 10 qs) 27 wkV0_20.S7
      [(26, 256, 264)] = true := by
  decide +kernel

theorem okV0_20_12 :
    edgeOk2 (srcσ wkV0_20.S8 [(274, (.reg .rax)), (268, (.lit (.var 268)))]) (((vd 0).cs id).getD 9 qs) (((vd 0).cs id).getD 9 qs) 27 wkV0_20.S8
      [] = true := by
  decide +kernel

theorem okV0_21_0 :
    edgeOk2 (srcσ wkV0_21.S0 [(268, (.lit (.var 268)))]) (((vd 0).cs id).getD 10 qs) (((vd 0).cs id).getD 10 qs) 27 wkV0_21.S0
      [] = true := by
  decide +kernel

theorem okV0_21_1 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S1) (((vd 0).cs id).getD 10 qs) snV0_21_1 27 wkV0_21.S1 [(26, 544, 548)] = true := by
  decide +kernel

theorem okCV0_21_1_0 :
    callOk2 (srcσ wkV0_21_1.S0 []) [] [] snV0_21_1 (((vd 0).cs id).getD 12 qs) 27 wkV0_21_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_21_3 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S3) (((vd 0).cs id).getD 10 qs) snV0_21_3 27 wkV0_21.S3 [(8, 464, 1448), (26, 552, 560), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV0_21_3_0 :
    callOk2 (srcσ wkV0_21_3.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snV0_21_3 (((vd 0).cs id).getD 13 qs) 27 wkV0_21_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_21_4 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S4) (((vd 0).cs id).getD 10 qs) snV0_21_4 27 wkV0_21.S4 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_21_4_0 :
    callOk2 (srcσ wkV0_21_4.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_21_4 (((vd 0).cs id).getD 16 qs) 27 wkV0_21_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_21_5 :
    edgeOk2 (srcσ wkV0_21.S5 []) (((vd 0).cs id).getD 10 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_21.S5
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV0_21_7 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S6) (((vd 0).cs id).getD 10 qs) snV0_21_7 27 wkV0_21.S6 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_21_7_0 :
    callOk2 (srcσ wkV0_21_7.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV0_21_7 (((vd 0).cs id).getD 15 qs) 27 wkV0_21_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_21_8 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S4) (((vd 0).cs id).getD 10 qs) snV0_21_8 27 wkV0_21.S4 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_21_8_0 :
    callOk2 (srcσ wkV0_21_8.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_21_8 (((vd 0).cs id).getD 16 qs) 27 wkV0_21_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_21_9 :
    edgeOk2 (srcσ wkV0_21.S5 []) (((vd 0).cs id).getD 10 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_21.S5
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV0_21_11 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S7) (((vd 0).cs id).getD 10 qs) snV0_21_11 27 wkV0_21.S7 [] = true := by
  decide +kernel

theorem okCV0_21_11_0 :
    callOk2 (srcσ wkV0_21_11.S0 []) [] [] snV0_21_11 (((vd 0).cs id).getD 11 qs) 27 wkV0_21_11.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

theorem okV0_22_1 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S1) (((vd 0).cs id).getD 11 qs) snV0_22_1 27 wkV0_22.S1 [(8, 464, 1448), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_22_1_0 :
    callOk2 (srcσ wkV0_22_1.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snV0_22_1 (((vd 0).cs id).getD 13 qs) 27 wkV0_22_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_22_2 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S2) (((vd 0).cs id).getD 11 qs) snV0_22_2 27 wkV0_22.S2 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_22_2_0 :
    callOk2 (srcσ wkV0_22_2.S0 [(276, (.reg .r12)), (277, (.lit (.var 905)))]) [] [] snV0_22_2 (((vd 0).cs id).getD 14 qs) 27 wkV0_22_2.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_22_3 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S3) (((vd 0).cs id).getD 11 qs) snV0_22_3 27 wkV0_22.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_22_3_0 :
    callOk2 (srcσ wkV0_22_3.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_22_3 (((vd 0).cs id).getD 16 qs) 27 wkV0_22_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_22_4 :
    edgeOk2 (srcσ wkV0_22.S4 []) (((vd 0).cs id).getD 11 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_22.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV0_22_6 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S5) (((vd 0).cs id).getD 11 qs) snV0_22_6 27 wkV0_22.S5 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_22_6_0 :
    callOk2 (srcσ wkV0_22_6.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV0_22_6 (((vd 0).cs id).getD 15 qs) 27 wkV0_22_6.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_22_7 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S3) (((vd 0).cs id).getD 11 qs) snV0_22_7 27 wkV0_22.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_22_7_0 :
    callOk2 (srcσ wkV0_22_7.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_22_7 (((vd 0).cs id).getD 16 qs) 27 wkV0_22_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_22_8 :
    edgeOk2 (srcσ wkV0_22.S4 []) (((vd 0).cs id).getD 11 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_22.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV0_22_10 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S6) (((vd 0).cs id).getD 11 qs) snV0_22_10 27 wkV0_22.S6 [] = true := by
  decide +kernel

theorem okCV0_22_10_0 :
    callOk2 (srcσ wkV0_22_10.S0 []) [] [] snV0_22_10 (((vd 0).cs id).getD 12 qs) 27 wkV0_22_10.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_0 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S0) (((vd 0).cs id).getD 12 qs) snV0_23_0 27 wkV0_23.S0 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_23_0_0 :
    callOk2 (srcσ wkV0_23_0.S0 [(276, (.reg .r12)), (277, (.lit (.var 905)))]) [] [] snV0_23_0 (((vd 0).cs id).getD 14 qs) 27 wkV0_23_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_1 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S1) (((vd 0).cs id).getD 12 qs) snV0_23_1 27 wkV0_23.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_23_1_0 :
    callOk2 (srcσ wkV0_23_1.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_23_1 (((vd 0).cs id).getD 16 qs) 27 wkV0_23_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_2 :
    edgeOk2 (srcσ wkV0_23.S2 []) (((vd 0).cs id).getD 12 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_23.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV0_23_4 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S3) (((vd 0).cs id).getD 12 qs) snV0_23_4 27 wkV0_23.S3 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_23_4_0 :
    callOk2 (srcσ wkV0_23_4.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV0_23_4 (((vd 0).cs id).getD 15 qs) 27 wkV0_23_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_5 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S1) (((vd 0).cs id).getD 12 qs) snV0_23_5 27 wkV0_23.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_23_5_0 :
    callOk2 (srcσ wkV0_23_5.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_23_5 (((vd 0).cs id).getD 16 qs) 27 wkV0_23_5.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_6 :
    edgeOk2 (srcσ wkV0_23.S2 []) (((vd 0).cs id).getD 12 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_23.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV0_23_8 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S4) (((vd 0).cs id).getD 12 qs) snV0_23_8 27 wkV0_23.S4 [(8, 464, 1448), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_23_8_0 :
    callOk2 (srcσ wkV0_23_8.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snV0_23_8 (((vd 0).cs id).getD 13 qs) 27 wkV0_23_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_9 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S0) (((vd 0).cs id).getD 12 qs) snV0_23_9 27 wkV0_23.S0 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_23_9_0 :
    callOk2 (srcσ wkV0_23_9.S0 [(276, (.reg .r12)), (277, (.lit (.var 905)))]) [] [] snV0_23_9 (((vd 0).cs id).getD 14 qs) 27 wkV0_23_9.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_10 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S1) (((vd 0).cs id).getD 12 qs) snV0_23_10 27 wkV0_23.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_23_10_0 :
    callOk2 (srcσ wkV0_23_10.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_23_10 (((vd 0).cs id).getD 16 qs) 27 wkV0_23_10.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_11 :
    edgeOk2 (srcσ wkV0_23.S2 []) (((vd 0).cs id).getD 12 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_23.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV0_23_13 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S3) (((vd 0).cs id).getD 12 qs) snV0_23_13 27 wkV0_23.S3 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_23_13_0 :
    callOk2 (srcσ wkV0_23_13.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV0_23_13 (((vd 0).cs id).getD 15 qs) 27 wkV0_23_13.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_14 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S1) (((vd 0).cs id).getD 12 qs) snV0_23_14 27 wkV0_23.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV0_23_14_0 :
    callOk2 (srcσ wkV0_23_14.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV0_23_14 (((vd 0).cs id).getD 16 qs) 27 wkV0_23_14.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_23_15 :
    edgeOk2 (srcσ wkV0_23.S2 []) (((vd 0).cs id).getD 12 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_23.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV0_24_0 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S0) (((vd 0).cs id).getD 13 qs) snV0_24_0 27 wkV0_24.S0 [(8, 1440, 1448), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV0_24_0_0 :
    callOk2 (srcσ wkV0_24_0.S0 []) [] [] snV0_24_0 (((vd 0).cs id).getD 14 qs) 27 wkV0_24_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_24_1 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S1) (((vd 0).cs id).getD 13 qs) snV0_24_1 27 wkV0_24.S1 [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV0_24_1_0 :
    callOk2 (srcσ wkV0_24_1.S0 []) [] [] snV0_24_1 (((vd 0).cs id).getD 16 qs) 27 wkV0_24_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_24_2 :
    edgeOk2 (srcσ wkV0_24.S2 []) (((vd 0).cs id).getD 13 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_24.S2
      [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okV0_24_4 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S3) (((vd 0).cs id).getD 13 qs) snV0_24_4 27 wkV0_24.S3 [(8, 1440, 1448), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV0_24_4_0 :
    callOk2 (srcσ wkV0_24_4.S0 []) [] [] snV0_24_4 (((vd 0).cs id).getD 15 qs) 27 wkV0_24_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_24_5 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S1) (((vd 0).cs id).getD 13 qs) snV0_24_5 27 wkV0_24.S1 [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV0_24_5_0 :
    callOk2 (srcσ wkV0_24_5.S0 []) [] [] snV0_24_5 (((vd 0).cs id).getD 16 qs) 27 wkV0_24_5.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_24_6 :
    edgeOk2 (srcσ wkV0_24.S2 []) (((vd 0).cs id).getD 13 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_24.S2
      [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okV0_24_8 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S4) (((vd 0).cs id).getD 13 qs) snV0_24_8 27 wkV0_24.S4 [(8, 1440, 1448), (26, 544, 549)] = true := by
  decide +kernel

theorem okCV0_24_8_0 :
    callOk2 (srcσ wkV0_24_8.S0 []) [] [] snV0_24_8 (((vd 0).cs id).getD 14 qs) 27 wkV0_24_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_24_9 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S5) (((vd 0).cs id).getD 13 qs) snV0_24_9 27 wkV0_24.S5 [(26, 536, 549)] = true := by
  decide +kernel

theorem okCV0_24_9_0 :
    callOk2 (srcσ wkV0_24_9.S0 []) [] [] snV0_24_9 (((vd 0).cs id).getD 16 qs) 27 wkV0_24_9.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_24_10 :
    edgeOk2 (srcσ wkV0_24.S6 []) (((vd 0).cs id).getD 13 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_24.S6
      [(26, 536, 549)] = true := by
  decide +kernel

theorem okV0_24_12 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S7) (((vd 0).cs id).getD 13 qs) snV0_24_12 27 wkV0_24.S7 [(8, 1440, 1448), (26, 544, 549)] = true := by
  decide +kernel

theorem okCV0_24_12_0 :
    callOk2 (srcσ wkV0_24_12.S0 []) [] [] snV0_24_12 (((vd 0).cs id).getD 15 qs) 27 wkV0_24_12.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_24_13 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S5) (((vd 0).cs id).getD 13 qs) snV0_24_13 27 wkV0_24.S5 [(26, 536, 549)] = true := by
  decide +kernel

theorem okCV0_24_13_0 :
    callOk2 (srcσ wkV0_24_13.S0 []) [] [] snV0_24_13 (((vd 0).cs id).getD 16 qs) 27 wkV0_24_13.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_24_14 :
    edgeOk2 (srcσ wkV0_24.S6 []) (((vd 0).cs id).getD 13 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_24.S6
      [(26, 536, 549)] = true := by
  decide +kernel

theorem okV0_25_0 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 14 qs) wkV0_25.S0) (((vd 0).cs id).getD 14 qs) snV0_25_0 27 wkV0_25.S0 [(8, 1440, 1448)] = true := by
  decide +kernel

theorem okCV0_25_0_0 :
    callOk2 (srcσ wkV0_25_0.S0 []) [] [] snV0_25_0 (((vd 0).cs id).getD 15 qs) 27 wkV0_25_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_25_1 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 14 qs) wkV0_25.S1) (((vd 0).cs id).getD 14 qs) snV0_25_1 27 wkV0_25.S1 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCV0_25_1_0 :
    callOk2 (srcσ wkV0_25_1.S0 []) [] [] snV0_25_1 (((vd 0).cs id).getD 16 qs) 27 wkV0_25_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_25_2 :
    edgeOk2 (srcσ wkV0_25.S2 []) (((vd 0).cs id).getD 14 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_25.S2
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okV0_25_4 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 14 qs) wkV0_25.S1) (((vd 0).cs id).getD 14 qs) snV0_25_4 27 wkV0_25.S1 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCV0_25_4_0 :
    callOk2 (srcσ wkV0_25_4.S0 []) [] [] snV0_25_4 (((vd 0).cs id).getD 16 qs) 27 wkV0_25_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_25_5 :
    edgeOk2 (srcσ wkV0_25.S2 []) (((vd 0).cs id).getD 14 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_25.S2
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okCV0_26_0 :
    callOk2 (srcσ wkV0_26.S0 []) [] [] (((vd 0).cs id).getD 15 qs) (((vd 0).cs id).getD 16 qs) 27 wkV0_26.S0
      [(9, 0, 8), (26, 536, 540)] [] [] = true := by
  decide +kernel

theorem okV0_26_1 :
    edgeOk2 (srcσ wkV0_26.S1 []) (((vd 0).cs id).getD 15 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_26.S1
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okCV0_26_3 :
    callOk2 (srcσ wkV0_26.S2 []) [] [] (((vd 0).cs id).getD 15 qs) (((vd 0).cs id).getD 16 qs) 27 wkV0_26.S2
      [(9, 0, 8), (26, 536, 541)] [] [] = true := by
  decide +kernel

theorem okV0_26_4 :
    edgeOk2 (srcσ wkV0_26.S3 []) (((vd 0).cs id).getD 15 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_26.S3
      [(26, 536, 541)] = true := by
  decide +kernel

theorem okV0_27_0 :
    edgeOk2 (srcσ wkV0_27.S0 []) (((vd 0).cs id).getD 16 qs) (((vd 0).cs id).getD 17 qs) 27 wkV0_27.S0
      [] = true := by
  decide +kernel

theorem okV0_28_0 :
    edgeOk2 (srcσ wkV0_28.S0 [(260, (.word 128))]) (((vd 0).cs id).getD 17 qs) (((vd 0).cs id).getD 19 qs) 27 wkV0_28.S0
      [(8, 128, 1184), (24, 0, 1)] = true := by
  decide +kernel

theorem okCV0_28_1 :
    callOk2 (srcσ wkV0_28.S1 [(260, (.reg .rbx))]) [] [] (((vd 0).cs id).getD 17 qs) (((vd 0).cs id).getD 19 qs) 27 wkV0_28.S1
      [(9, 0, 8), (8, 128, 1184), (24, 0, 1)] [] [] = true := by
  decide +kernel

theorem okV0_28_2 :
    edgeOk2 (srcσ wkV0_28.S2 [(239, (.reg .r12)), (240, (.reg .rcx)), (206, (.reg .rbx)), (207, (.reg .r10)), (208, (.reg .rdi)), (210, (.reg .r11)), (211, (.reg .r9)), (212, (.reg .rdx)), (214, (.reg .r8)), (215, (.reg .r14)), (216, (.reg .rsi)), (217, (.reg .r15)), (209, (.word 160)), (213, (.word 128)), (241, (.lit (.bin .add .W64 (.var 645) (.lit 0))))]) (((vd 0).cs id).getD 17 qs) (((vd 0).cs id).getD 18 qs) 27 wkV0_28.S2
      [(8, 128, 168), (24, 0, 1)] = true := by
  decide +kernel

theorem okV0_29_0 :
    edgeOk2 (srcσ wkV0_29.S0 [(260, (.word 128))]) (((vd 0).cs id).getD 18 qs) (((vd 0).cs id).getD 19 qs) 27 wkV0_29.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okCV0_29_1 :
    callOk2 (srcσ wkV0_29.S1 [(260, (.lit (.var 213)))]) [] [] (((vd 0).cs id).getD 18 qs) (((vd 0).cs id).getD 19 qs) 27 wkV0_29.S1
      [(9, 0, 8), (8, 1088, 1184)] [] [] = true := by
  decide +kernel

theorem okV0_29_2 :
    edgeOk2 (srcσ wkV0_29.S2 [(239, (.reg .r12))]) (((vd 0).cs id).getD 18 qs) (((vd 0).cs id).getD 18 qs) 28 wkV0_29.S2
      [] = true := by
  decide +kernel

theorem okV0_29_3 :
    edgeOk2 (srcσ wkV0_29.S3 [(260, (.word 128))]) (((vd 0).cs id).getD 18 qs) (((vd 0).cs id).getD 19 qs) 27 wkV0_29.S3
      [(8, 128, 1184)] = true := by
  decide +kernel

theorem okCV0_29_4 :
    callOk2 (srcσ wkV0_29.S4 [(260, (.lit (.bin .xor .W64 (.load 27 80 8) (.var 213))))]) [] [] (((vd 0).cs id).getD 18 qs) (((vd 0).cs id).getD 19 qs) 27 wkV0_29.S4
      [(9, 0, 8), (8, 128, 1184)] [] [] = true := by
  decide +kernel

theorem okV0_29_5 :
    edgeOk2 (srcσ wkV0_29.S5 [(239, (.reg .r12)), (206, (.reg .rbx)), (207, (.reg .r10)), (208, (.reg .rdi)), (210, (.reg .r11)), (211, (.reg .r9)), (212, (.reg .rdx)), (214, (.reg .r8)), (215, (.reg .r14)), (216, (.reg .rsi)), (217, (.reg .r15)), (209, (.word 160)), (213, (.word 128))]) (((vd 0).cs id).getD 18 qs) (((vd 0).cs id).getD 18 qs) 28 wkV0_29.S5
      [(8, 128, 168)] = true := by
  decide +kernel

theorem okV0_30_0 :
    edgeOk2 (srcσ wkV0_30.S0 []) (((vd 0).cs id).getD 19 qs) (tn 0) 26 wkV0_30.S0
      [] = true := by
  decide +kernel

theorem okV0_31_0 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 20 qs) wkV0_31.S0) (((vd 0).cs id).getD 20 qs) snV0_31_0 27 wkV0_31.S0 [(8, 160, 168), (26, 536, 540)] = true := by
  decide +kernel

theorem okCV0_31_0_0 :
    callOk2 (srcσ wkV0_31_0.S0 []) [] [] snV0_31_0 (((vd 0).cs id).getD 4 qs) 27 wkV0_31_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV0_31_3 :
    edgeOk2 (srcσ wkV0_31.S3 [(269, (.reg .r12)), (270, (.reg .r14)), (271, (.reg .rbx)), (268, (.lit (.lit 0))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) (((vd 0).cs id).getD 20 qs) (((vd 0).cs id).getD 6 qs) 27 wkV0_31.S3
      [(26, 0, 540), (8, 40, 168)] = true := by
  decide +kernel

theorem okV0_31_4 :
    edgeOk2 (srcσ wkV0_31.S4 [(268, (.lit (.lit 0)))]) (((vd 0).cs id).getD 20 qs) (((vd 0).cs id).getD 5 qs) 27 wkV0_31.S4
      [(26, 0, 540), (8, 40, 168)] = true := by
  decide +kernel

theorem okV0_31_5 :
    edgeOk2 (snapσ (((vd 0).cs id).getD 20 qs) wkV0_31.S5) (((vd 0).cs id).getD 20 qs) snV0_31_5 27 wkV0_31.S5 [(8, 160, 168)] = true := by
  decide +kernel

theorem okCV0_31_5_0 :
    callOk2 (srcσ wkV0_31_5.S0 []) [] [] snV0_31_5 (((vd 0).cs id).getD 3 qs) 27 wkV0_31_5.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

end

/-! ## RSP at the panics: the local area's base (`q_leafPanic`) -/

public section

theorem rspV0_2_S0 : wkV0_2.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_4_S0 : wkV0_4.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_4_S1 : wkV0_4.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_14_S0 : wkV0_14.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_14_S1 : wkV0_14.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_15_S0 : wkV0_15.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_15_S3 : wkV0_15.S3.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_20_S1 : wkV0_20.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_20_S4 : wkV0_20.S4.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_21_S2 : wkV0_21.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_21_S5 : wkV0_21.S5.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_22_S0 : wkV0_22.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_22_S4 : wkV0_22.S4.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_23_S2 : wkV0_23.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_23_S5 : wkV0_23.S5.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_24_S2 : wkV0_24.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_24_S6 : wkV0_24.S6.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_25_S2 : wkV0_25.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_26_S1 : wkV0_26.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_26_S3 : wkV0_26.S3.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_27_S0 : wkV0_27.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_31_S1 : wkV0_31.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV0_31_S2 : wkV0_31.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkV0_0_0 : edgeQK (snapσ (tl 0) wkV0_0.S0) (tl 0) snV0_0_0 26 [(8, 96, 2320)] = true := by decide +kernel
theorem qkV0_0_3 : edgeQK (snapσ (tl 0) wkV0_0.S3) (tl 0) snV0_0_3 26 [(8, 368, 2144)] = true := by decide +kernel
theorem qkV0_11_1 : edgeQK (snapσ (((vd 0).cs id).getD 0 qs) wkV0_11.S1) (((vd 0).cs id).getD 0 qs) snV0_11_1 27 [] = true := by decide +kernel
theorem qkV0_11_3 : edgeQK (snapσ (((vd 0).cs id).getD 0 qs) wkV0_11.S3) (((vd 0).cs id).getD 0 qs) snV0_11_3 27 [] = true := by decide +kernel
theorem qkV0_11_4 : edgeQK (snapσ (((vd 0).cs id).getD 0 qs) wkV0_11.S4) (((vd 0).cs id).getD 0 qs) snV0_11_4 27 [] = true := by decide +kernel
theorem qkV0_21_11 : edgeQK (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S7) (((vd 0).cs id).getD 10 qs) snV0_21_11 27 [] = true := by decide +kernel
theorem qkV0_22_10 : edgeQK (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S6) (((vd 0).cs id).getD 11 qs) snV0_22_10 27 [] = true := by decide +kernel
theorem qkV0_25_0 : edgeQK (snapσ (((vd 0).cs id).getD 14 qs) wkV0_25.S0) (((vd 0).cs id).getD 14 qs) snV0_25_0 27 [(8, 1440, 1448)] = true := by decide +kernel
theorem qkV0_31_5 : edgeQK (snapσ (((vd 0).cs id).getD 20 qs) wkV0_31.S5) (((vd 0).cs id).getD 20 qs) snV0_31_5 27 [(8, 160, 168)] = true := by decide +kernel

end

/-! ## The edges writing the `Pool` (`edgeW`), decided here on the walks' own states (`q_leafPool`) -/

public section

theorem pwV0_14_3 : edgeW (srcσ wkV0_14.S3 [(268, (.lit (.lit 0)))]) (((vd 0).cs id).getD 3 qs) (((vd 0).cs id).getD 5 qs) 27 [(8, 40, 64), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel
theorem pwV0_15_2 : edgeW (srcσ wkV0_15.S2 [(268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1))))))]) (((vd 0).cs id).getD 4 qs) (((vd 0).cs id).getD 5 qs) 27 [(8, 40, 64), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel
theorem pwV0_20_0 : edgeW (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S0) (((vd 0).cs id).getD 9 qs) snV0_20_0 27 [(26, 544, 548), (26, 256, 264)] = true := by decide +kernel
theorem pwV0_20_2 : edgeW (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S2) (((vd 0).cs id).getD 9 qs) snV0_20_2 27 [(8, 464, 1448), (26, 552, 560), (26, 544, 548), (26, 256, 264)] = true := by decide +kernel
theorem pwV0_20_3 : edgeW (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S3) (((vd 0).cs id).getD 9 qs) snV0_20_3 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV0_20_4 : edgeW (srcσ wkV0_20.S4 []) (((vd 0).cs id).getD 9 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV0_20_6 : edgeW (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S5) (((vd 0).cs id).getD 9 qs) snV0_20_6 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV0_20_7 : edgeW (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S3) (((vd 0).cs id).getD 9 qs) snV0_20_7 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV0_20_8 : edgeW (srcσ wkV0_20.S4 []) (((vd 0).cs id).getD 9 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwV0_20_10 : edgeW (snapσ (((vd 0).cs id).getD 9 qs) wkV0_20.S6) (((vd 0).cs id).getD 9 qs) snV0_20_10 27 [(26, 256, 264)] = true := by decide +kernel
theorem pwV0_20_11 : edgeW (srcσ wkV0_20.S7 [(275, (.reg .rax)), (268, (.lit (.var 268)))]) (((vd 0).cs id).getD 9 qs) (((vd 0).cs id).getD 10 qs) 27 [(26, 256, 264)] = true := by decide +kernel
theorem pwV0_21_1 : edgeW (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S1) (((vd 0).cs id).getD 10 qs) snV0_21_1 27 [(26, 544, 548)] = true := by decide +kernel
theorem pwV0_21_3 : edgeW (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S3) (((vd 0).cs id).getD 10 qs) snV0_21_3 27 [(8, 464, 1448), (26, 552, 560), (26, 544, 548)] = true := by decide +kernel
theorem pwV0_21_4 : edgeW (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S4) (((vd 0).cs id).getD 10 qs) snV0_21_4 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_21_5 : edgeW (srcσ wkV0_21.S5 []) (((vd 0).cs id).getD 10 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_21_7 : edgeW (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S6) (((vd 0).cs id).getD 10 qs) snV0_21_7 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_21_8 : edgeW (snapσ (((vd 0).cs id).getD 10 qs) wkV0_21.S4) (((vd 0).cs id).getD 10 qs) snV0_21_8 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_21_9 : edgeW (srcσ wkV0_21.S5 []) (((vd 0).cs id).getD 10 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_22_1 : edgeW (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S1) (((vd 0).cs id).getD 11 qs) snV0_22_1 27 [(8, 464, 1448), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_22_2 : edgeW (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S2) (((vd 0).cs id).getD 11 qs) snV0_22_2 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_22_3 : edgeW (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S3) (((vd 0).cs id).getD 11 qs) snV0_22_3 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_22_4 : edgeW (srcσ wkV0_22.S4 []) (((vd 0).cs id).getD 11 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_22_6 : edgeW (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S5) (((vd 0).cs id).getD 11 qs) snV0_22_6 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_22_7 : edgeW (snapσ (((vd 0).cs id).getD 11 qs) wkV0_22.S3) (((vd 0).cs id).getD 11 qs) snV0_22_7 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_22_8 : edgeW (srcσ wkV0_22.S4 []) (((vd 0).cs id).getD 11 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_0 : edgeW (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S0) (((vd 0).cs id).getD 12 qs) snV0_23_0 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_1 : edgeW (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S1) (((vd 0).cs id).getD 12 qs) snV0_23_1 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_2 : edgeW (srcσ wkV0_23.S2 []) (((vd 0).cs id).getD 12 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_4 : edgeW (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S3) (((vd 0).cs id).getD 12 qs) snV0_23_4 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_5 : edgeW (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S1) (((vd 0).cs id).getD 12 qs) snV0_23_5 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_6 : edgeW (srcσ wkV0_23.S2 []) (((vd 0).cs id).getD 12 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_8 : edgeW (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S4) (((vd 0).cs id).getD 12 qs) snV0_23_8 27 [(8, 464, 1448), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_9 : edgeW (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S0) (((vd 0).cs id).getD 12 qs) snV0_23_9 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_10 : edgeW (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S1) (((vd 0).cs id).getD 12 qs) snV0_23_10 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_11 : edgeW (srcσ wkV0_23.S2 []) (((vd 0).cs id).getD 12 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_13 : edgeW (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S3) (((vd 0).cs id).getD 12 qs) snV0_23_13 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_14 : edgeW (snapσ (((vd 0).cs id).getD 12 qs) wkV0_23.S1) (((vd 0).cs id).getD 12 qs) snV0_23_14 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_23_15 : edgeW (srcσ wkV0_23.S2 []) (((vd 0).cs id).getD 12 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV0_24_0 : edgeW (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S0) (((vd 0).cs id).getD 13 qs) snV0_24_0 27 [(8, 1440, 1448), (26, 544, 548)] = true := by decide +kernel
theorem pwV0_24_1 : edgeW (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S1) (((vd 0).cs id).getD 13 qs) snV0_24_1 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwV0_24_2 : edgeW (srcσ wkV0_24.S2 []) (((vd 0).cs id).getD 13 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwV0_24_4 : edgeW (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S3) (((vd 0).cs id).getD 13 qs) snV0_24_4 27 [(8, 1440, 1448), (26, 544, 548)] = true := by decide +kernel
theorem pwV0_24_5 : edgeW (snapσ (((vd 0).cs id).getD 13 qs) wkV0_24.S1) (((vd 0).cs id).getD 13 qs) snV0_24_5 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwV0_24_6 : edgeW (srcσ wkV0_24.S2 []) (((vd 0).cs id).getD 13 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwV0_25_1 : edgeW (snapσ (((vd 0).cs id).getD 14 qs) wkV0_25.S1) (((vd 0).cs id).getD 14 qs) snV0_25_1 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV0_25_2 : edgeW (srcσ wkV0_25.S2 []) (((vd 0).cs id).getD 14 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV0_25_4 : edgeW (snapσ (((vd 0).cs id).getD 14 qs) wkV0_25.S1) (((vd 0).cs id).getD 14 qs) snV0_25_4 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV0_25_5 : edgeW (srcσ wkV0_25.S2 []) (((vd 0).cs id).getD 14 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV0_26_1 : edgeW (srcσ wkV0_26.S1 []) (((vd 0).cs id).getD 15 qs) (((vd 0).cs id).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV0_31_0 : edgeW (snapσ (((vd 0).cs id).getD 20 qs) wkV0_31.S0) (((vd 0).cs id).getD 20 qs) snV0_31_0 27 [(8, 160, 168), (26, 536, 540)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
