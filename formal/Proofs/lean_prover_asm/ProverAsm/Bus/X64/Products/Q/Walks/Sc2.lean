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
# `gkr::prove_products_with`: `Q`'s walks, `round_message_scalar` of tree 2 and its dispatch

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
sym_walk wkSc2_19 := run code jumpTargets stops ((sdCs 2).getD 7 qs).i ((sdCs 2).getD 7 qs).S
sym_walk wkSc2_20 := run code jumpTargets stops ((sdCs 2).getD 8 qs).i ((sdCs 2).getD 8 qs).S
sym_walk wkSc2_21 := run code jumpTargets (stops ++ calls) ((sdCs 2).getD 9 qs).i ((sdCs 2).getD 9 qs).S
@[expose] public section

def snSc2_21_0 : Cut2 := snap ((sdCs 2).getD 9 qs) wkSc2_21.S0 4966

end

sym_walk wkSc2_21_0 := run code jumpTargets stops snSc2_21_0.i snSc2_21_0.S
@[expose] public section

def snSc2_21_2 : Cut2 := snap ((sdCs 2).getD 9 qs) wkSc2_21.S2 5050

end

sym_walk wkSc2_21_2 := run code jumpTargets stops snSc2_21_2.i snSc2_21_2.S
@[expose] public section

def snSc2_21_3 : Cut2 := snap ((sdCs 2).getD 9 qs) wkSc2_21.S3 5020

end

sym_walk wkSc2_21_3 := run code jumpTargets stops snSc2_21_3.i snSc2_21_3.S
@[expose] public section

def snSc2_21_6 : Cut2 := snap ((sdCs 2).getD 9 qs) wkSc2_21.S5 5060

end

sym_walk wkSc2_21_6 := run code jumpTargets stops snSc2_21_6.i snSc2_21_6.S
@[expose] public section

def snSc2_21_7 : Cut2 := snap ((sdCs 2).getD 9 qs) wkSc2_21.S3 5020

end

sym_walk wkSc2_21_7 := run code jumpTargets stops snSc2_21_7.i snSc2_21_7.S
@[expose] public section

def snSc2_21_10 : Cut2 := snap ((sdCs 2).getD 9 qs) wkSc2_21.S6 4960

end

sym_walk wkSc2_21_10 := run code jumpTargets stops snSc2_21_10.i snSc2_21_10.S
sym_walk wkSc2_22 := run code jumpTargets (stops ++ calls) ((sdCs 2).getD 10 qs).i ((sdCs 2).getD 10 qs).S
@[expose] public section

def snSc2_22_1 : Cut2 := snap ((sdCs 2).getD 10 qs) wkSc2_22.S1 4966

end

sym_walk wkSc2_22_1 := run code jumpTargets stops snSc2_22_1.i snSc2_22_1.S
@[expose] public section

def snSc2_22_3 : Cut2 := snap ((sdCs 2).getD 10 qs) wkSc2_22.S3 5050

end

sym_walk wkSc2_22_3 := run code jumpTargets stops snSc2_22_3.i snSc2_22_3.S
@[expose] public section

def snSc2_22_4 : Cut2 := snap ((sdCs 2).getD 10 qs) wkSc2_22.S4 5020

end

sym_walk wkSc2_22_4 := run code jumpTargets stops snSc2_22_4.i snSc2_22_4.S
@[expose] public section

def snSc2_22_7 : Cut2 := snap ((sdCs 2).getD 10 qs) wkSc2_22.S6 5060

end

sym_walk wkSc2_22_7 := run code jumpTargets stops snSc2_22_7.i snSc2_22_7.S
@[expose] public section

def snSc2_22_8 : Cut2 := snap ((sdCs 2).getD 10 qs) wkSc2_22.S4 5020

end

sym_walk wkSc2_22_8 := run code jumpTargets stops snSc2_22_8.i snSc2_22_8.S
@[expose] public section

def snSc2_22_11 : Cut2 := snap ((sdCs 2).getD 10 qs) wkSc2_22.S7 4960

end

sym_walk wkSc2_22_11 := run code jumpTargets stops snSc2_22_11.i snSc2_22_11.S
sym_walk wkSc2_23 := run code jumpTargets (stops ++ calls) ((sdCs 2).getD 11 qs).i ((sdCs 2).getD 11 qs).S
@[expose] public section

def snSc2_23_1 : Cut2 := snap ((sdCs 2).getD 11 qs) wkSc2_23.S1 5050

end

sym_walk wkSc2_23_1 := run code jumpTargets stops snSc2_23_1.i snSc2_23_1.S
@[expose] public section

def snSc2_23_2 : Cut2 := snap ((sdCs 2).getD 11 qs) wkSc2_23.S2 5007

end

sym_walk wkSc2_23_2 := run code jumpTargets stops snSc2_23_2.i snSc2_23_2.S
@[expose] public section

def snSc2_23_3 : Cut2 := snap ((sdCs 2).getD 11 qs) wkSc2_23.S3 5020

end

sym_walk wkSc2_23_3 := run code jumpTargets stops snSc2_23_3.i snSc2_23_3.S
@[expose] public section

def snSc2_23_6 : Cut2 := snap ((sdCs 2).getD 11 qs) wkSc2_23.S5 5060

end

sym_walk wkSc2_23_6 := run code jumpTargets stops snSc2_23_6.i snSc2_23_6.S
@[expose] public section

def snSc2_23_7 : Cut2 := snap ((sdCs 2).getD 11 qs) wkSc2_23.S3 5020

end

sym_walk wkSc2_23_7 := run code jumpTargets stops snSc2_23_7.i snSc2_23_7.S
@[expose] public section

def snSc2_23_10 : Cut2 := snap ((sdCs 2).getD 11 qs) wkSc2_23.S6 4966

end

sym_walk wkSc2_23_10 := run code jumpTargets stops snSc2_23_10.i snSc2_23_10.S
sym_walk wkSc2_24 := run code jumpTargets (stops ++ calls) ((sdCs 2).getD 12 qs).i ((sdCs 2).getD 12 qs).S
@[expose] public section

def snSc2_24_0 : Cut2 := snap ((sdCs 2).getD 12 qs) wkSc2_24.S0 5007

end

sym_walk wkSc2_24_0 := run code jumpTargets stops snSc2_24_0.i snSc2_24_0.S
@[expose] public section

def snSc2_24_1 : Cut2 := snap ((sdCs 2).getD 12 qs) wkSc2_24.S1 5020

end

sym_walk wkSc2_24_1 := run code jumpTargets stops snSc2_24_1.i snSc2_24_1.S
@[expose] public section

def snSc2_24_4 : Cut2 := snap ((sdCs 2).getD 12 qs) wkSc2_24.S3 5060

end

sym_walk wkSc2_24_4 := run code jumpTargets stops snSc2_24_4.i snSc2_24_4.S
@[expose] public section

def snSc2_24_5 : Cut2 := snap ((sdCs 2).getD 12 qs) wkSc2_24.S1 5020

end

sym_walk wkSc2_24_5 := run code jumpTargets stops snSc2_24_5.i snSc2_24_5.S
@[expose] public section

def snSc2_24_8 : Cut2 := snap ((sdCs 2).getD 12 qs) wkSc2_24.S4 5050

end

sym_walk wkSc2_24_8 := run code jumpTargets stops snSc2_24_8.i snSc2_24_8.S
@[expose] public section

def snSc2_24_9 : Cut2 := snap ((sdCs 2).getD 12 qs) wkSc2_24.S0 5007

end

sym_walk wkSc2_24_9 := run code jumpTargets stops snSc2_24_9.i snSc2_24_9.S
@[expose] public section

def snSc2_24_10 : Cut2 := snap ((sdCs 2).getD 12 qs) wkSc2_24.S1 5020

end

sym_walk wkSc2_24_10 := run code jumpTargets stops snSc2_24_10.i snSc2_24_10.S
@[expose] public section

def snSc2_24_13 : Cut2 := snap ((sdCs 2).getD 12 qs) wkSc2_24.S3 5060

end

sym_walk wkSc2_24_13 := run code jumpTargets stops snSc2_24_13.i snSc2_24_13.S
@[expose] public section

def snSc2_24_14 : Cut2 := snap ((sdCs 2).getD 12 qs) wkSc2_24.S1 5020

end

sym_walk wkSc2_24_14 := run code jumpTargets stops snSc2_24_14.i snSc2_24_14.S
sym_walk wkSc2_25 := run code jumpTargets (stops ++ calls) ((sdCs 2).getD 13 qs).i ((sdCs 2).getD 13 qs).S
@[expose] public section

def snSc2_25_0 : Cut2 := snap ((sdCs 2).getD 13 qs) wkSc2_25.S0 5007

end

sym_walk wkSc2_25_0 := run code jumpTargets stops snSc2_25_0.i snSc2_25_0.S
@[expose] public section

def snSc2_25_1 : Cut2 := snap ((sdCs 2).getD 13 qs) wkSc2_25.S1 5020

end

sym_walk wkSc2_25_1 := run code jumpTargets stops snSc2_25_1.i snSc2_25_1.S
@[expose] public section

def snSc2_25_4 : Cut2 := snap ((sdCs 2).getD 13 qs) wkSc2_25.S3 5060

end

sym_walk wkSc2_25_4 := run code jumpTargets stops snSc2_25_4.i snSc2_25_4.S
@[expose] public section

def snSc2_25_5 : Cut2 := snap ((sdCs 2).getD 13 qs) wkSc2_25.S1 5020

end

sym_walk wkSc2_25_5 := run code jumpTargets stops snSc2_25_5.i snSc2_25_5.S
@[expose] public section

def snSc2_25_8 : Cut2 := snap ((sdCs 2).getD 13 qs) wkSc2_25.S4 5007

end

sym_walk wkSc2_25_8 := run code jumpTargets stops snSc2_25_8.i snSc2_25_8.S
@[expose] public section

def snSc2_25_9 : Cut2 := snap ((sdCs 2).getD 13 qs) wkSc2_25.S5 5020

end

sym_walk wkSc2_25_9 := run code jumpTargets stops snSc2_25_9.i snSc2_25_9.S
@[expose] public section

def snSc2_25_12 : Cut2 := snap ((sdCs 2).getD 13 qs) wkSc2_25.S7 5060

end

sym_walk wkSc2_25_12 := run code jumpTargets stops snSc2_25_12.i snSc2_25_12.S
@[expose] public section

def snSc2_25_13 : Cut2 := snap ((sdCs 2).getD 13 qs) wkSc2_25.S5 5020

end

sym_walk wkSc2_25_13 := run code jumpTargets stops snSc2_25_13.i snSc2_25_13.S
sym_walk wkSc2_26 := run code jumpTargets (stops ++ calls) ((sdCs 2).getD 14 qs).i ((sdCs 2).getD 14 qs).S
@[expose] public section

def snSc2_26_0 : Cut2 := snap ((sdCs 2).getD 14 qs) wkSc2_26.S0 5060

end

sym_walk wkSc2_26_0 := run code jumpTargets stops snSc2_26_0.i snSc2_26_0.S
@[expose] public section

def snSc2_26_1 : Cut2 := snap ((sdCs 2).getD 14 qs) wkSc2_26.S1 5020

end

sym_walk wkSc2_26_1 := run code jumpTargets stops snSc2_26_1.i snSc2_26_1.S
@[expose] public section

def snSc2_26_4 : Cut2 := snap ((sdCs 2).getD 14 qs) wkSc2_26.S1 5020

end

sym_walk wkSc2_26_4 := run code jumpTargets stops snSc2_26_4.i snSc2_26_4.S
sym_walk wkSc2_27 := run code jumpTargets stops ((sdCs 2).getD 15 qs).i ((sdCs 2).getD 15 qs).S
sym_walk wkSc2_28 := run code jumpTargets stops ((sdCs 2).getD 16 qs).i ((sdCs 2).getD 16 qs).S
sym_walk wkSc2_29 := run code jumpTargets stops ((sdCs 2).getD 17 qs).i ((sdCs 2).getD 17 qs).S
sym_walk wkSc2_30 := run code jumpTargets stops ((sdCs 2).getD 18 qs).i ((sdCs 2).getD 18 qs).S
sym_walk wkSc2_31 := run code jumpTargets stops ((sdCs 2).getD 19 qs).i ((sdCs 2).getD 19 qs).S
sym_walk wkSc2_32 := run code jumpTargets (stops ++ calls) ((sdCs 2).getD 20 qs).i ((sdCs 2).getD 20 qs).S
@[expose] public section

def snSc2_32_0 : Cut2 := snap ((sdCs 2).getD 20 qs) wkSc2_32.S0 4937

end

sym_walk wkSc2_32_0 := run code jumpTargets stops snSc2_32_0.i snSc2_32_0.S
@[expose] public section

def snSc2_32_5 : Cut2 := snap ((sdCs 2).getD 20 qs) wkSc2_32.S5 4931

end

sym_walk wkSc2_32_5 := run code jumpTargets stops snSc2_32_5.i snSc2_32_5.S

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

theorem okSc2_19_0 :
    edgeOk2 (srcσ wkSc2_19.S0 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 7 qs) ((sdCs 2).getD 5 qs) 27 wkSc2_19.S0
      [] = true := by
  decide +kernel

theorem okSc2_19_1 :
    edgeOk2 (srcσ wkSc2_19.S0 [(270, (.reg .rbx)), (268, (.lit (.var 268))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.var 269) (.bin .add .W64 (.lit 24) (.var 270))) (.lit 24))))]) ((sdCs 2).getD 7 qs) ((sdCs 2).getD 6 qs) 27 wkSc2_19.S0
      [] = true := by
  decide +kernel

theorem okSc2_20_0 :
    edgeOk2 (srcσ wkSc2_20.S0 [(274, (.reg .rax)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 8 qs) ((sdCs 2).getD 9 qs) 27 wkSc2_20.S0
      [] = true := by
  decide +kernel

theorem okSc2_21_0 :
    edgeOk2 (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S0) ((sdCs 2).getD 9 qs) snSc2_21_0 27 wkSc2_21.S0 [(26, 544, 548), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc2_21_0_0 :
    callOk2 (srcσ wkSc2_21_0.S0 []) [] [] snSc2_21_0 ((sdCs 2).getD 12 qs) 27 wkSc2_21_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_21_2 :
    edgeOk2 (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S2) ((sdCs 2).getD 9 qs) snSc2_21_2 27 wkSc2_21.S2 [(8, 128, 344), (26, 552, 560), (26, 544, 548), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc2_21_2_0 :
    callOk2 (srcσ wkSc2_21_2.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snSc2_21_2 ((sdCs 2).getD 13 qs) 27 wkSc2_21_2.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_21_3 :
    edgeOk2 (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S3) ((sdCs 2).getD 9 qs) snSc2_21_3 27 wkSc2_21.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc2_21_3_0 :
    callOk2 (srcσ wkSc2_21_3.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_21_3 ((sdCs 2).getD 16 qs) 27 wkSc2_21_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_21_4 :
    edgeOk2 (srcσ wkSc2_21.S4 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 9 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_21.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okSc2_21_6 :
    edgeOk2 (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S5) ((sdCs 2).getD 9 qs) snSc2_21_6 27 wkSc2_21.S5 [(8, 128, 136), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc2_21_6_0 :
    callOk2 (srcσ wkSc2_21_6.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc2_21_6 ((sdCs 2).getD 15 qs) 27 wkSc2_21_6.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_21_7 :
    edgeOk2 (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S3) ((sdCs 2).getD 9 qs) snSc2_21_7 27 wkSc2_21.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc2_21_7_0 :
    callOk2 (srcσ wkSc2_21_7.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_21_7 ((sdCs 2).getD 16 qs) 27 wkSc2_21_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_21_8 :
    edgeOk2 (srcσ wkSc2_21.S4 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 9 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_21.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okSc2_21_10 :
    edgeOk2 (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S6) ((sdCs 2).getD 9 qs) snSc2_21_10 27 wkSc2_21.S6 [(26, 256, 264)] = true := by
  decide +kernel

theorem okCSc2_21_10_0 :
    callOk2 (srcσ wkSc2_21_10.S0 []) [] [] snSc2_21_10 ((sdCs 2).getD 11 qs) 27 wkSc2_21_10.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

theorem okSc2_21_11 :
    edgeOk2 (srcσ wkSc2_21.S7 [(275, (.reg .rax)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 9 qs) ((sdCs 2).getD 10 qs) 27 wkSc2_21.S7
      [(26, 256, 264)] = true := by
  decide +kernel

theorem okSc2_21_12 :
    edgeOk2 (srcσ wkSc2_21.S8 [(274, (.reg .rax)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 9 qs) ((sdCs 2).getD 9 qs) 27 wkSc2_21.S8
      [] = true := by
  decide +kernel

theorem okSc2_22_0 :
    edgeOk2 (srcσ wkSc2_22.S0 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 10 qs) ((sdCs 2).getD 10 qs) 27 wkSc2_22.S0
      [] = true := by
  decide +kernel

theorem okSc2_22_1 :
    edgeOk2 (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S1) ((sdCs 2).getD 10 qs) snSc2_22_1 27 wkSc2_22.S1 [(26, 544, 548)] = true := by
  decide +kernel

theorem okCSc2_22_1_0 :
    callOk2 (srcσ wkSc2_22_1.S0 []) [] [] snSc2_22_1 ((sdCs 2).getD 12 qs) 27 wkSc2_22_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_22_3 :
    edgeOk2 (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S3) ((sdCs 2).getD 10 qs) snSc2_22_3 27 wkSc2_22.S3 [(8, 128, 344), (26, 552, 560), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc2_22_3_0 :
    callOk2 (srcσ wkSc2_22_3.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snSc2_22_3 ((sdCs 2).getD 13 qs) 27 wkSc2_22_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_22_4 :
    edgeOk2 (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S4) ((sdCs 2).getD 10 qs) snSc2_22_4 27 wkSc2_22.S4 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_22_4_0 :
    callOk2 (srcσ wkSc2_22_4.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_22_4 ((sdCs 2).getD 16 qs) 27 wkSc2_22_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_22_5 :
    edgeOk2 (srcσ wkSc2_22.S5 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 10 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_22.S5
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc2_22_7 :
    edgeOk2 (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S6) ((sdCs 2).getD 10 qs) snSc2_22_7 27 wkSc2_22.S6 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_22_7_0 :
    callOk2 (srcσ wkSc2_22_7.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc2_22_7 ((sdCs 2).getD 15 qs) 27 wkSc2_22_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_22_8 :
    edgeOk2 (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S4) ((sdCs 2).getD 10 qs) snSc2_22_8 27 wkSc2_22.S4 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_22_8_0 :
    callOk2 (srcσ wkSc2_22_8.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_22_8 ((sdCs 2).getD 16 qs) 27 wkSc2_22_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_22_9 :
    edgeOk2 (srcσ wkSc2_22.S5 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 10 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_22.S5
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc2_22_11 :
    edgeOk2 (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S7) ((sdCs 2).getD 10 qs) snSc2_22_11 27 wkSc2_22.S7 [] = true := by
  decide +kernel

theorem okCSc2_22_11_0 :
    callOk2 (srcσ wkSc2_22_11.S0 []) [] [] snSc2_22_11 ((sdCs 2).getD 11 qs) 27 wkSc2_22_11.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

theorem okSc2_23_1 :
    edgeOk2 (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S1) ((sdCs 2).getD 11 qs) snSc2_23_1 27 wkSc2_23.S1 [(8, 128, 344), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_23_1_0 :
    callOk2 (srcσ wkSc2_23_1.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snSc2_23_1 ((sdCs 2).getD 13 qs) 27 wkSc2_23_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_23_2 :
    edgeOk2 (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S2) ((sdCs 2).getD 11 qs) snSc2_23_2 27 wkSc2_23.S2 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_23_2_0 :
    callOk2 (srcσ wkSc2_23_2.S0 [(276, (.reg .r12)), (277, (.lit (.var 906)))]) [] [] snSc2_23_2 ((sdCs 2).getD 14 qs) 27 wkSc2_23_2.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_23_3 :
    edgeOk2 (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S3) ((sdCs 2).getD 11 qs) snSc2_23_3 27 wkSc2_23.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_23_3_0 :
    callOk2 (srcσ wkSc2_23_3.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_23_3 ((sdCs 2).getD 16 qs) 27 wkSc2_23_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_23_4 :
    edgeOk2 (srcσ wkSc2_23.S4 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 11 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_23.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc2_23_6 :
    edgeOk2 (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S5) ((sdCs 2).getD 11 qs) snSc2_23_6 27 wkSc2_23.S5 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_23_6_0 :
    callOk2 (srcσ wkSc2_23_6.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc2_23_6 ((sdCs 2).getD 15 qs) 27 wkSc2_23_6.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_23_7 :
    edgeOk2 (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S3) ((sdCs 2).getD 11 qs) snSc2_23_7 27 wkSc2_23.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_23_7_0 :
    callOk2 (srcσ wkSc2_23_7.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_23_7 ((sdCs 2).getD 16 qs) 27 wkSc2_23_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_23_8 :
    edgeOk2 (srcσ wkSc2_23.S4 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 11 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_23.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc2_23_10 :
    edgeOk2 (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S6) ((sdCs 2).getD 11 qs) snSc2_23_10 27 wkSc2_23.S6 [] = true := by
  decide +kernel

theorem okCSc2_23_10_0 :
    callOk2 (srcσ wkSc2_23_10.S0 []) [] [] snSc2_23_10 ((sdCs 2).getD 12 qs) 27 wkSc2_23_10.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_0 :
    edgeOk2 (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S0) ((sdCs 2).getD 12 qs) snSc2_24_0 27 wkSc2_24.S0 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_24_0_0 :
    callOk2 (srcσ wkSc2_24_0.S0 [(276, (.reg .r12)), (277, (.lit (.var 906)))]) [] [] snSc2_24_0 ((sdCs 2).getD 14 qs) 27 wkSc2_24_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_1 :
    edgeOk2 (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S1) ((sdCs 2).getD 12 qs) snSc2_24_1 27 wkSc2_24.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_24_1_0 :
    callOk2 (srcσ wkSc2_24_1.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_24_1 ((sdCs 2).getD 16 qs) 27 wkSc2_24_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_2 :
    edgeOk2 (srcσ wkSc2_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 12 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_24.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc2_24_4 :
    edgeOk2 (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S3) ((sdCs 2).getD 12 qs) snSc2_24_4 27 wkSc2_24.S3 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_24_4_0 :
    callOk2 (srcσ wkSc2_24_4.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc2_24_4 ((sdCs 2).getD 15 qs) 27 wkSc2_24_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_5 :
    edgeOk2 (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S1) ((sdCs 2).getD 12 qs) snSc2_24_5 27 wkSc2_24.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_24_5_0 :
    callOk2 (srcσ wkSc2_24_5.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_24_5 ((sdCs 2).getD 16 qs) 27 wkSc2_24_5.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_6 :
    edgeOk2 (srcσ wkSc2_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 12 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_24.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc2_24_8 :
    edgeOk2 (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S4) ((sdCs 2).getD 12 qs) snSc2_24_8 27 wkSc2_24.S4 [(8, 128, 344), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_24_8_0 :
    callOk2 (srcσ wkSc2_24_8.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snSc2_24_8 ((sdCs 2).getD 13 qs) 27 wkSc2_24_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_9 :
    edgeOk2 (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S0) ((sdCs 2).getD 12 qs) snSc2_24_9 27 wkSc2_24.S0 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_24_9_0 :
    callOk2 (srcσ wkSc2_24_9.S0 [(276, (.reg .r12)), (277, (.lit (.var 906)))]) [] [] snSc2_24_9 ((sdCs 2).getD 14 qs) 27 wkSc2_24_9.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_10 :
    edgeOk2 (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S1) ((sdCs 2).getD 12 qs) snSc2_24_10 27 wkSc2_24.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_24_10_0 :
    callOk2 (srcσ wkSc2_24_10.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_24_10 ((sdCs 2).getD 16 qs) 27 wkSc2_24_10.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_11 :
    edgeOk2 (srcσ wkSc2_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 12 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_24.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc2_24_13 :
    edgeOk2 (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S3) ((sdCs 2).getD 12 qs) snSc2_24_13 27 wkSc2_24.S3 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_24_13_0 :
    callOk2 (srcσ wkSc2_24_13.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc2_24_13 ((sdCs 2).getD 15 qs) 27 wkSc2_24_13.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_14 :
    edgeOk2 (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S1) ((sdCs 2).getD 12 qs) snSc2_24_14 27 wkSc2_24.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc2_24_14_0 :
    callOk2 (srcσ wkSc2_24_14.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc2_24_14 ((sdCs 2).getD 16 qs) 27 wkSc2_24_14.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_24_15 :
    edgeOk2 (srcσ wkSc2_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 12 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_24.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc2_25_0 :
    edgeOk2 (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S0) ((sdCs 2).getD 13 qs) snSc2_25_0 27 wkSc2_25.S0 [(8, 128, 136), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc2_25_0_0 :
    callOk2 (srcσ wkSc2_25_0.S0 []) [] [] snSc2_25_0 ((sdCs 2).getD 14 qs) 27 wkSc2_25_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_25_1 :
    edgeOk2 (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S1) ((sdCs 2).getD 13 qs) snSc2_25_1 27 wkSc2_25.S1 [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc2_25_1_0 :
    callOk2 (srcσ wkSc2_25_1.S0 [(254, (.reg .r15))]) [] [] snSc2_25_1 ((sdCs 2).getD 16 qs) 27 wkSc2_25_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_25_2 :
    edgeOk2 (srcσ wkSc2_25.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 13 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_25.S2
      [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okSc2_25_4 :
    edgeOk2 (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S3) ((sdCs 2).getD 13 qs) snSc2_25_4 27 wkSc2_25.S3 [(8, 128, 136), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc2_25_4_0 :
    callOk2 (srcσ wkSc2_25_4.S0 []) [] [] snSc2_25_4 ((sdCs 2).getD 15 qs) 27 wkSc2_25_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_25_5 :
    edgeOk2 (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S1) ((sdCs 2).getD 13 qs) snSc2_25_5 27 wkSc2_25.S1 [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc2_25_5_0 :
    callOk2 (srcσ wkSc2_25_5.S0 [(254, (.reg .r15))]) [] [] snSc2_25_5 ((sdCs 2).getD 16 qs) 27 wkSc2_25_5.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_25_6 :
    edgeOk2 (srcσ wkSc2_25.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 13 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_25.S2
      [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okSc2_25_8 :
    edgeOk2 (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S4) ((sdCs 2).getD 13 qs) snSc2_25_8 27 wkSc2_25.S4 [(8, 128, 136), (26, 544, 549)] = true := by
  decide +kernel

theorem okCSc2_25_8_0 :
    callOk2 (srcσ wkSc2_25_8.S0 []) [] [] snSc2_25_8 ((sdCs 2).getD 14 qs) 27 wkSc2_25_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_25_9 :
    edgeOk2 (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S5) ((sdCs 2).getD 13 qs) snSc2_25_9 27 wkSc2_25.S5 [(26, 536, 549)] = true := by
  decide +kernel

theorem okCSc2_25_9_0 :
    callOk2 (srcσ wkSc2_25_9.S0 [(254, (.reg .r15))]) [] [] snSc2_25_9 ((sdCs 2).getD 16 qs) 27 wkSc2_25_9.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_25_10 :
    edgeOk2 (srcσ wkSc2_25.S6 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 13 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_25.S6
      [(26, 536, 549)] = true := by
  decide +kernel

theorem okSc2_25_12 :
    edgeOk2 (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S7) ((sdCs 2).getD 13 qs) snSc2_25_12 27 wkSc2_25.S7 [(8, 128, 136), (26, 544, 549)] = true := by
  decide +kernel

theorem okCSc2_25_12_0 :
    callOk2 (srcσ wkSc2_25_12.S0 []) [] [] snSc2_25_12 ((sdCs 2).getD 15 qs) 27 wkSc2_25_12.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_25_13 :
    edgeOk2 (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S5) ((sdCs 2).getD 13 qs) snSc2_25_13 27 wkSc2_25.S5 [(26, 536, 549)] = true := by
  decide +kernel

theorem okCSc2_25_13_0 :
    callOk2 (srcσ wkSc2_25_13.S0 [(254, (.reg .r15))]) [] [] snSc2_25_13 ((sdCs 2).getD 16 qs) 27 wkSc2_25_13.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_25_14 :
    edgeOk2 (srcσ wkSc2_25.S6 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 13 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_25.S6
      [(26, 536, 549)] = true := by
  decide +kernel

theorem okSc2_26_0 :
    edgeOk2 (snapσ ((sdCs 2).getD 14 qs) wkSc2_26.S0) ((sdCs 2).getD 14 qs) snSc2_26_0 27 wkSc2_26.S0 [(8, 128, 136)] = true := by
  decide +kernel

theorem okCSc2_26_0_0 :
    callOk2 (srcσ wkSc2_26_0.S0 []) [] [] snSc2_26_0 ((sdCs 2).getD 15 qs) 27 wkSc2_26_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_26_1 :
    edgeOk2 (snapσ ((sdCs 2).getD 14 qs) wkSc2_26.S1) ((sdCs 2).getD 14 qs) snSc2_26_1 27 wkSc2_26.S1 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc2_26_1_0 :
    callOk2 (srcσ wkSc2_26_1.S0 [(254, (.reg .r15))]) [] [] snSc2_26_1 ((sdCs 2).getD 16 qs) 27 wkSc2_26_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_26_2 :
    edgeOk2 (srcσ wkSc2_26.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 14 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_26.S2
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okSc2_26_4 :
    edgeOk2 (snapσ ((sdCs 2).getD 14 qs) wkSc2_26.S1) ((sdCs 2).getD 14 qs) snSc2_26_4 27 wkSc2_26.S1 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc2_26_4_0 :
    callOk2 (srcσ wkSc2_26_4.S0 [(254, (.reg .r15))]) [] [] snSc2_26_4 ((sdCs 2).getD 16 qs) 27 wkSc2_26_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_26_5 :
    edgeOk2 (srcσ wkSc2_26.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 14 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_26.S2
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc2_27_0 :
    callOk2 (srcσ wkSc2_27.S0 [(254, (.reg .r15))]) [] [] ((sdCs 2).getD 15 qs) ((sdCs 2).getD 16 qs) 27 wkSc2_27.S0
      [(9, 0, 8), (26, 536, 540)] [] [] = true := by
  decide +kernel

theorem okSc2_27_1 :
    edgeOk2 (srcσ wkSc2_27.S1 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 15 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_27.S1
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc2_27_3 :
    callOk2 (srcσ wkSc2_27.S2 [(254, (.reg .r15))]) [] [] ((sdCs 2).getD 15 qs) ((sdCs 2).getD 16 qs) 27 wkSc2_27.S2
      [(9, 0, 8), (26, 536, 541)] [] [] = true := by
  decide +kernel

theorem okSc2_27_4 :
    edgeOk2 (srcσ wkSc2_27.S3 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 15 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_27.S3
      [(26, 536, 541)] = true := by
  decide +kernel

theorem okSc2_28_0 :
    edgeOk2 (srcσ wkSc2_28.S0 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 16 qs) ((sdCs 2).getD 17 qs) 27 wkSc2_28.S0
      [] = true := by
  decide +kernel

theorem okSc2_29_0 :
    edgeOk2 (srcσ wkSc2_29.S0 [(254, (.word 128)), (268, (.lit (.var 268))), (209, (.word 160))]) ((sdCs 2).getD 17 qs) ((sdCs 2).getD 19 qs) 27 wkSc2_29.S0
      [(8, 128, 1184), (24, 0, 1)] = true := by
  decide +kernel

theorem okCSc2_29_1 :
    callOk2 (srcσ wkSc2_29.S1 [(254, (.reg .rbx)), (209, (.reg .rbx))]) [] [] ((sdCs 2).getD 17 qs) ((sdCs 2).getD 19 qs) 27 wkSc2_29.S1
      [(9, 0, 8), (8, 128, 1184), (24, 0, 1)] [] [] = true := by
  decide +kernel

theorem okSc2_29_2 :
    edgeOk2 (srcσ wkSc2_29.S2 [(239, (.reg .r15)), (240, (.reg .rcx)), (206, (.reg .r11)), (207, (.reg .r10)), (208, (.reg .rdi)), (210, (.reg .r12)), (211, (.reg .r8)), (212, (.reg .rdx)), (214, (.reg .r9)), (215, (.reg .rbx)), (216, (.reg .r14)), (217, (.reg .rsi)), (268, (.lit (.var 268))), (209, (.word 160)), (213, (.word 128)), (241, (.lit (.bin .add .W64 (.var 645) (.lit 0))))]) ((sdCs 2).getD 17 qs) ((sdCs 2).getD 18 qs) 27 wkSc2_29.S2
      [(8, 128, 168), (24, 0, 1)] = true := by
  decide +kernel

theorem okSc2_30_0 :
    edgeOk2 (srcσ wkSc2_30.S0 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 18 qs) ((sdCs 2).getD 19 qs) 27 wkSc2_30.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okCSc2_30_1 :
    callOk2 (srcσ wkSc2_30.S1 [(254, (.lit (.var 213)))]) [] [] ((sdCs 2).getD 18 qs) ((sdCs 2).getD 19 qs) 27 wkSc2_30.S1
      [(9, 0, 8), (8, 1088, 1184)] [] [] = true := by
  decide +kernel

theorem okSc2_30_2 :
    edgeOk2 (srcσ wkSc2_30.S2 [(239, (.reg .r15)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 18 qs) ((sdCs 2).getD 18 qs) 28 wkSc2_30.S2
      [] = true := by
  decide +kernel

theorem okSc2_30_3 :
    edgeOk2 (srcσ wkSc2_30.S3 [(254, (.word 128)), (268, (.lit (.var 268))), (209, (.word 160))]) ((sdCs 2).getD 18 qs) ((sdCs 2).getD 19 qs) 27 wkSc2_30.S3
      [(8, 128, 1184)] = true := by
  decide +kernel

theorem okCSc2_30_4 :
    callOk2 (srcσ wkSc2_30.S4 [(254, (.lit (.bin .xor .W64 (.load 27 16 8) (.var 213)))), (209, (.lit (.bin .xor .W64 (.bin .or .W64 (.un .trunc .W32 (.load 27 40 8)) (.bin .shl .W64 (.bin .shr .W64 (.load 27 40 8) (.lit 32)) (.lit 32))) (.var 209))))]) [] [] ((sdCs 2).getD 18 qs) ((sdCs 2).getD 19 qs) 27 wkSc2_30.S4
      [(9, 0, 8), (8, 128, 1184)] [] [] = true := by
  decide +kernel

theorem okSc2_30_5 :
    edgeOk2 (srcσ wkSc2_30.S5 [(239, (.reg .r15)), (206, (.reg .r11)), (207, (.reg .r10)), (208, (.reg .rdi)), (210, (.reg .r12)), (211, (.reg .r8)), (212, (.reg .rdx)), (214, (.reg .r9)), (215, (.reg .rbx)), (216, (.reg .r14)), (217, (.reg .rsi)), (268, (.lit (.var 268))), (209, (.word 160)), (213, (.word 128))]) ((sdCs 2).getD 18 qs) ((sdCs 2).getD 18 qs) 28 wkSc2_30.S5
      [(8, 128, 168)] = true := by
  decide +kernel

theorem okSc2_31_0 :
    edgeOk2 (srcσ wkSc2_31.S0 []) ((sdCs 2).getD 19 qs) (ta 2) 26 wkSc2_31.S0
      [] = true := by
  decide +kernel

theorem okSc2_32_0 :
    edgeOk2 (snapσ ((sdCs 2).getD 20 qs) wkSc2_32.S0) ((sdCs 2).getD 20 qs) snSc2_32_0 27 wkSc2_32.S0 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc2_32_0_0 :
    callOk2 (srcσ wkSc2_32_0.S0 []) [] [] snSc2_32_0 ((sdCs 2).getD 4 qs) 27 wkSc2_32_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc2_32_3 :
    edgeOk2 (srcσ wkSc2_32.S3 [(269, (.reg .r14)), (270, (.reg .rbx)), (271, (.reg .r12)), (268, (.lit (.lit 0))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) ((sdCs 2).getD 20 qs) ((sdCs 2).getD 6 qs) 27 wkSc2_32.S3
      [(26, 0, 540), (8, 40, 1448)] = true := by
  decide +kernel

theorem okSc2_32_4 :
    edgeOk2 (srcσ wkSc2_32.S4 [(268, (.lit (.lit 0)))]) ((sdCs 2).getD 20 qs) ((sdCs 2).getD 5 qs) 27 wkSc2_32.S4
      [(26, 0, 540), (8, 40, 1448)] = true := by
  decide +kernel

theorem okSc2_32_5 :
    edgeOk2 (snapσ ((sdCs 2).getD 20 qs) wkSc2_32.S5) ((sdCs 2).getD 20 qs) snSc2_32_5 27 wkSc2_32.S5 [] = true := by
  decide +kernel

theorem okCSc2_32_5_0 :
    callOk2 (srcσ wkSc2_32_5.S0 []) [] [] snSc2_32_5 ((sdCs 2).getD 3 qs) 27 wkSc2_32_5.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

end

/-! ## RSP at the panics: the local area's base (`q_leafPanic`) -/

public section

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
theorem rspSc2_21_S1 : wkSc2_21.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_21_S4 : wkSc2_21.S4.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_22_S2 : wkSc2_22.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_22_S5 : wkSc2_22.S5.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_23_S0 : wkSc2_23.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_23_S4 : wkSc2_23.S4.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_24_S2 : wkSc2_24.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_24_S5 : wkSc2_24.S5.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_25_S2 : wkSc2_25.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_25_S6 : wkSc2_25.S6.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_26_S2 : wkSc2_26.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_27_S1 : wkSc2_27.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_27_S3 : wkSc2_27.S3.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_28_S0 : wkSc2_28.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_32_S1 : wkSc2_32.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc2_32_S2 : wkSc2_32.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkSc2_2_0 : edgeQK (snapσ (sp 2) wkSc2_2.S0) (sp 2) snSc2_2_0 26 [(8, 40, 1696)] = true := by decide +kernel
theorem qkSc2_2_3 : edgeQK (snapσ (sp 2) wkSc2_2.S3) (sp 2) snSc2_2_3 26 [(8, 40, 1696)] = true := by decide +kernel
theorem qkSc2_12_1 : edgeQK (snapσ ((sdCs 2).getD 0 qs) wkSc2_12.S1) ((sdCs 2).getD 0 qs) snSc2_12_1 27 [(8, 216, 224)] = true := by decide +kernel
theorem qkSc2_12_3 : edgeQK (snapσ ((sdCs 2).getD 0 qs) wkSc2_12.S3) ((sdCs 2).getD 0 qs) snSc2_12_3 27 [(8, 216, 224)] = true := by decide +kernel
theorem qkSc2_12_4 : edgeQK (snapσ ((sdCs 2).getD 0 qs) wkSc2_12.S4) ((sdCs 2).getD 0 qs) snSc2_12_4 27 [(8, 216, 224)] = true := by decide +kernel
theorem qkSc2_22_11 : edgeQK (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S7) ((sdCs 2).getD 10 qs) snSc2_22_11 27 [] = true := by decide +kernel
theorem qkSc2_23_10 : edgeQK (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S6) ((sdCs 2).getD 11 qs) snSc2_23_10 27 [] = true := by decide +kernel
theorem qkSc2_26_0 : edgeQK (snapσ ((sdCs 2).getD 14 qs) wkSc2_26.S0) ((sdCs 2).getD 14 qs) snSc2_26_0 27 [(8, 128, 136)] = true := by decide +kernel
theorem qkSc2_32_5 : edgeQK (snapσ ((sdCs 2).getD 20 qs) wkSc2_32.S5) ((sdCs 2).getD 20 qs) snSc2_32_5 27 [] = true := by decide +kernel

end

/-! ## The edges writing the `Pool` (`edgeW`), decided here on the walks' own states (`q_leafPool`) -/

public section

theorem pwSc2_15_3 : edgeW (srcσ wkSc2_15.S3 [(268, (.lit (.lit 0)))]) ((sdCs 2).getD 3 qs) ((sdCs 2).getD 5 qs) 27 [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel
theorem pwSc2_16_2 : edgeW (srcσ wkSc2_16.S2 [(268, (.lit (.un .trunc .W32 (.bin .merge .W8 (.reg .rax) (.bin .xor .W8 (.reg .rax) (.lit 1))))))]) ((sdCs 2).getD 4 qs) ((sdCs 2).getD 5 qs) 27 [(8, 40, 1448), (26, 0, 8), (26, 256, 264), (26, 384, 392), (26, 128, 136), (26, 528, 536), (26, 520, 528), (26, 512, 520)] = true := by decide +kernel
theorem pwSc2_21_0 : edgeW (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S0) ((sdCs 2).getD 9 qs) snSc2_21_0 27 [(26, 544, 548), (26, 256, 264)] = true := by decide +kernel
theorem pwSc2_21_2 : edgeW (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S2) ((sdCs 2).getD 9 qs) snSc2_21_2 27 [(8, 128, 344), (26, 552, 560), (26, 544, 548), (26, 256, 264)] = true := by decide +kernel
theorem pwSc2_21_3 : edgeW (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S3) ((sdCs 2).getD 9 qs) snSc2_21_3 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc2_21_4 : edgeW (srcσ wkSc2_21.S4 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 9 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc2_21_6 : edgeW (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S5) ((sdCs 2).getD 9 qs) snSc2_21_6 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc2_21_7 : edgeW (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S3) ((sdCs 2).getD 9 qs) snSc2_21_7 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc2_21_8 : edgeW (srcσ wkSc2_21.S4 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 9 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc2_21_10 : edgeW (snapσ ((sdCs 2).getD 9 qs) wkSc2_21.S6) ((sdCs 2).getD 9 qs) snSc2_21_10 27 [(26, 256, 264)] = true := by decide +kernel
theorem pwSc2_21_11 : edgeW (srcσ wkSc2_21.S7 [(275, (.reg .rax)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 9 qs) ((sdCs 2).getD 10 qs) 27 [(26, 256, 264)] = true := by decide +kernel
theorem pwSc2_22_1 : edgeW (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S1) ((sdCs 2).getD 10 qs) snSc2_22_1 27 [(26, 544, 548)] = true := by decide +kernel
theorem pwSc2_22_3 : edgeW (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S3) ((sdCs 2).getD 10 qs) snSc2_22_3 27 [(8, 128, 344), (26, 552, 560), (26, 544, 548)] = true := by decide +kernel
theorem pwSc2_22_4 : edgeW (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S4) ((sdCs 2).getD 10 qs) snSc2_22_4 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_22_5 : edgeW (srcσ wkSc2_22.S5 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 10 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_22_7 : edgeW (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S6) ((sdCs 2).getD 10 qs) snSc2_22_7 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_22_8 : edgeW (snapσ ((sdCs 2).getD 10 qs) wkSc2_22.S4) ((sdCs 2).getD 10 qs) snSc2_22_8 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_22_9 : edgeW (srcσ wkSc2_22.S5 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 10 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_23_1 : edgeW (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S1) ((sdCs 2).getD 11 qs) snSc2_23_1 27 [(8, 128, 344), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_23_2 : edgeW (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S2) ((sdCs 2).getD 11 qs) snSc2_23_2 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_23_3 : edgeW (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S3) ((sdCs 2).getD 11 qs) snSc2_23_3 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_23_4 : edgeW (srcσ wkSc2_23.S4 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 11 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_23_6 : edgeW (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S5) ((sdCs 2).getD 11 qs) snSc2_23_6 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_23_7 : edgeW (snapσ ((sdCs 2).getD 11 qs) wkSc2_23.S3) ((sdCs 2).getD 11 qs) snSc2_23_7 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_23_8 : edgeW (srcσ wkSc2_23.S4 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 11 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_0 : edgeW (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S0) ((sdCs 2).getD 12 qs) snSc2_24_0 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_1 : edgeW (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S1) ((sdCs 2).getD 12 qs) snSc2_24_1 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_2 : edgeW (srcσ wkSc2_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 12 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_4 : edgeW (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S3) ((sdCs 2).getD 12 qs) snSc2_24_4 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_5 : edgeW (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S1) ((sdCs 2).getD 12 qs) snSc2_24_5 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_6 : edgeW (srcσ wkSc2_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 12 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_8 : edgeW (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S4) ((sdCs 2).getD 12 qs) snSc2_24_8 27 [(8, 128, 344), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_9 : edgeW (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S0) ((sdCs 2).getD 12 qs) snSc2_24_9 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_10 : edgeW (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S1) ((sdCs 2).getD 12 qs) snSc2_24_10 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_11 : edgeW (srcσ wkSc2_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 12 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_13 : edgeW (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S3) ((sdCs 2).getD 12 qs) snSc2_24_13 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_14 : edgeW (snapσ ((sdCs 2).getD 12 qs) wkSc2_24.S1) ((sdCs 2).getD 12 qs) snSc2_24_14 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_24_15 : edgeW (srcσ wkSc2_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 2).getD 12 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc2_25_0 : edgeW (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S0) ((sdCs 2).getD 13 qs) snSc2_25_0 27 [(8, 128, 136), (26, 544, 548)] = true := by decide +kernel
theorem pwSc2_25_1 : edgeW (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S1) ((sdCs 2).getD 13 qs) snSc2_25_1 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwSc2_25_2 : edgeW (srcσ wkSc2_25.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 13 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwSc2_25_4 : edgeW (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S3) ((sdCs 2).getD 13 qs) snSc2_25_4 27 [(8, 128, 136), (26, 544, 548)] = true := by decide +kernel
theorem pwSc2_25_5 : edgeW (snapσ ((sdCs 2).getD 13 qs) wkSc2_25.S1) ((sdCs 2).getD 13 qs) snSc2_25_5 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwSc2_25_6 : edgeW (srcσ wkSc2_25.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 13 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwSc2_26_1 : edgeW (snapσ ((sdCs 2).getD 14 qs) wkSc2_26.S1) ((sdCs 2).getD 14 qs) snSc2_26_1 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc2_26_2 : edgeW (srcσ wkSc2_26.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 14 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc2_26_4 : edgeW (snapσ ((sdCs 2).getD 14 qs) wkSc2_26.S1) ((sdCs 2).getD 14 qs) snSc2_26_4 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc2_26_5 : edgeW (srcσ wkSc2_26.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 14 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc2_27_1 : edgeW (srcσ wkSc2_27.S1 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 2).getD 15 qs) ((sdCs 2).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc2_32_0 : edgeW (snapσ ((sdCs 2).getD 20 qs) wkSc2_32.S0) ((sdCs 2).getD 20 qs) snSc2_32_0 27 [(26, 536, 540)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
