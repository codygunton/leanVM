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
# `gkr::prove_products_with`: `Q`'s walks (part 2 of 3, walks 21 to 23), `vertical::message` of tree 1 and its dispatch

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkV1_21 := run code jumpTargets (stops ++ calls) (((vd 1).cs id).getD 10 qs).i (((vd 1).cs id).getD 10 qs).S
@[expose] public section

def snV1_21_1 : Cut2 := snap (((vd 1).cs id).getD 10 qs) wkV1_21.S1 4952

end

sym_walk wkV1_21_1 := run code jumpTargets stops snV1_21_1.i snV1_21_1.S
@[expose] public section

def snV1_21_3 : Cut2 := snap (((vd 1).cs id).getD 10 qs) wkV1_21.S3 5030

end

sym_walk wkV1_21_3 := run code jumpTargets stops snV1_21_3.i snV1_21_3.S
@[expose] public section

def snV1_21_4 : Cut2 := snap (((vd 1).cs id).getD 10 qs) wkV1_21.S4 4993

end

sym_walk wkV1_21_4 := run code jumpTargets stops snV1_21_4.i snV1_21_4.S
@[expose] public section

def snV1_21_7 : Cut2 := snap (((vd 1).cs id).getD 10 qs) wkV1_21.S6 5040

end

sym_walk wkV1_21_7 := run code jumpTargets stops snV1_21_7.i snV1_21_7.S
@[expose] public section

def snV1_21_8 : Cut2 := snap (((vd 1).cs id).getD 10 qs) wkV1_21.S4 4993

end

sym_walk wkV1_21_8 := run code jumpTargets stops snV1_21_8.i snV1_21_8.S
@[expose] public section

def snV1_21_11 : Cut2 := snap (((vd 1).cs id).getD 10 qs) wkV1_21.S7 4946

end

sym_walk wkV1_21_11 := run code jumpTargets stops snV1_21_11.i snV1_21_11.S
sym_walk wkV1_22 := run code jumpTargets (stops ++ calls) (((vd 1).cs id).getD 11 qs).i (((vd 1).cs id).getD 11 qs).S
@[expose] public section

def snV1_22_1 : Cut2 := snap (((vd 1).cs id).getD 11 qs) wkV1_22.S1 5030

end

sym_walk wkV1_22_1 := run code jumpTargets stops snV1_22_1.i snV1_22_1.S
@[expose] public section

def snV1_22_2 : Cut2 := snap (((vd 1).cs id).getD 11 qs) wkV1_22.S2 4980

end

sym_walk wkV1_22_2 := run code jumpTargets stops snV1_22_2.i snV1_22_2.S
@[expose] public section

def snV1_22_3 : Cut2 := snap (((vd 1).cs id).getD 11 qs) wkV1_22.S3 4993

end

sym_walk wkV1_22_3 := run code jumpTargets stops snV1_22_3.i snV1_22_3.S
@[expose] public section

def snV1_22_6 : Cut2 := snap (((vd 1).cs id).getD 11 qs) wkV1_22.S5 5040

end

sym_walk wkV1_22_6 := run code jumpTargets stops snV1_22_6.i snV1_22_6.S
@[expose] public section

def snV1_22_7 : Cut2 := snap (((vd 1).cs id).getD 11 qs) wkV1_22.S3 4993

end

sym_walk wkV1_22_7 := run code jumpTargets stops snV1_22_7.i snV1_22_7.S
@[expose] public section

def snV1_22_10 : Cut2 := snap (((vd 1).cs id).getD 11 qs) wkV1_22.S6 4952

end

sym_walk wkV1_22_10 := run code jumpTargets stops snV1_22_10.i snV1_22_10.S
sym_walk wkV1_23 := run code jumpTargets (stops ++ calls) (((vd 1).cs id).getD 12 qs).i (((vd 1).cs id).getD 12 qs).S
@[expose] public section

def snV1_23_0 : Cut2 := snap (((vd 1).cs id).getD 12 qs) wkV1_23.S0 4980

end

sym_walk wkV1_23_0 := run code jumpTargets stops snV1_23_0.i snV1_23_0.S
@[expose] public section

def snV1_23_1 : Cut2 := snap (((vd 1).cs id).getD 12 qs) wkV1_23.S1 4993

end

sym_walk wkV1_23_1 := run code jumpTargets stops snV1_23_1.i snV1_23_1.S
@[expose] public section

def snV1_23_4 : Cut2 := snap (((vd 1).cs id).getD 12 qs) wkV1_23.S3 5040

end

sym_walk wkV1_23_4 := run code jumpTargets stops snV1_23_4.i snV1_23_4.S
@[expose] public section

def snV1_23_5 : Cut2 := snap (((vd 1).cs id).getD 12 qs) wkV1_23.S1 4993

end

sym_walk wkV1_23_5 := run code jumpTargets stops snV1_23_5.i snV1_23_5.S
@[expose] public section

def snV1_23_8 : Cut2 := snap (((vd 1).cs id).getD 12 qs) wkV1_23.S4 5030

end

sym_walk wkV1_23_8 := run code jumpTargets stops snV1_23_8.i snV1_23_8.S
@[expose] public section

def snV1_23_9 : Cut2 := snap (((vd 1).cs id).getD 12 qs) wkV1_23.S0 4980

end

sym_walk wkV1_23_9 := run code jumpTargets stops snV1_23_9.i snV1_23_9.S
@[expose] public section

def snV1_23_10 : Cut2 := snap (((vd 1).cs id).getD 12 qs) wkV1_23.S1 4993

end

sym_walk wkV1_23_10 := run code jumpTargets stops snV1_23_10.i snV1_23_10.S
@[expose] public section

def snV1_23_13 : Cut2 := snap (((vd 1).cs id).getD 12 qs) wkV1_23.S3 5040

end

sym_walk wkV1_23_13 := run code jumpTargets stops snV1_23_13.i snV1_23_13.S
@[expose] public section

def snV1_23_14 : Cut2 := snap (((vd 1).cs id).getD 12 qs) wkV1_23.S1 4993

end

sym_walk wkV1_23_14 := run code jumpTargets stops snV1_23_14.i snV1_23_14.S
public section

theorem okV1_21_0 :
    edgeOk2 (srcσ wkV1_21.S0 [(268, (.lit (.var 268)))]) (((vd 1).cs id).getD 10 qs) (((vd 1).cs id).getD 10 qs) 27 wkV1_21.S0
      [] = true := by
  decide +kernel

theorem okV1_21_1 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S1) (((vd 1).cs id).getD 10 qs) snV1_21_1 27 wkV1_21.S1 [(26, 544, 548)] = true := by
  decide +kernel

theorem okCV1_21_1_0 :
    callOk2 (srcσ wkV1_21_1.S0 []) [] [] snV1_21_1 (((vd 1).cs id).getD 12 qs) 27 wkV1_21_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_21_3 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S3) (((vd 1).cs id).getD 10 qs) snV1_21_3 27 wkV1_21.S3 [(8, 464, 1448), (26, 552, 560), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV1_21_3_0 :
    callOk2 (srcσ wkV1_21_3.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snV1_21_3 (((vd 1).cs id).getD 13 qs) 27 wkV1_21_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_21_4 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S4) (((vd 1).cs id).getD 10 qs) snV1_21_4 27 wkV1_21.S4 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_21_4_0 :
    callOk2 (srcσ wkV1_21_4.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV1_21_4 (((vd 1).cs id).getD 16 qs) 27 wkV1_21_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_21_5 :
    edgeOk2 (srcσ wkV1_21.S5 []) (((vd 1).cs id).getD 10 qs) (((vd 1).cs id).getD 17 qs) 27 wkV1_21.S5
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV1_21_7 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S6) (((vd 1).cs id).getD 10 qs) snV1_21_7 27 wkV1_21.S6 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_21_7_0 :
    callOk2 (srcσ wkV1_21_7.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV1_21_7 (((vd 1).cs id).getD 15 qs) 27 wkV1_21_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_21_8 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S4) (((vd 1).cs id).getD 10 qs) snV1_21_8 27 wkV1_21.S4 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_21_8_0 :
    callOk2 (srcσ wkV1_21_8.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV1_21_8 (((vd 1).cs id).getD 16 qs) 27 wkV1_21_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_21_9 :
    edgeOk2 (srcσ wkV1_21.S5 []) (((vd 1).cs id).getD 10 qs) (((vd 1).cs id).getD 17 qs) 27 wkV1_21.S5
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV1_21_11 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S7) (((vd 1).cs id).getD 10 qs) snV1_21_11 27 wkV1_21.S7 [] = true := by
  decide +kernel

theorem okCV1_21_11_0 :
    callOk2 (srcσ wkV1_21_11.S0 []) [] [] snV1_21_11 (((vd 1).cs id).getD 11 qs) 27 wkV1_21_11.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

theorem okV1_22_1 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S1) (((vd 1).cs id).getD 11 qs) snV1_22_1 27 wkV1_22.S1 [(8, 464, 1448), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_22_1_0 :
    callOk2 (srcσ wkV1_22_1.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snV1_22_1 (((vd 1).cs id).getD 13 qs) 27 wkV1_22_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_22_2 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S2) (((vd 1).cs id).getD 11 qs) snV1_22_2 27 wkV1_22.S2 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_22_2_0 :
    callOk2 (srcσ wkV1_22_2.S0 [(276, (.reg .r12)), (277, (.lit (.var 905)))]) [] [] snV1_22_2 (((vd 1).cs id).getD 14 qs) 27 wkV1_22_2.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_22_3 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S3) (((vd 1).cs id).getD 11 qs) snV1_22_3 27 wkV1_22.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_22_3_0 :
    callOk2 (srcσ wkV1_22_3.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV1_22_3 (((vd 1).cs id).getD 16 qs) 27 wkV1_22_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_22_4 :
    edgeOk2 (srcσ wkV1_22.S4 []) (((vd 1).cs id).getD 11 qs) (((vd 1).cs id).getD 17 qs) 27 wkV1_22.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV1_22_6 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S5) (((vd 1).cs id).getD 11 qs) snV1_22_6 27 wkV1_22.S5 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_22_6_0 :
    callOk2 (srcσ wkV1_22_6.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV1_22_6 (((vd 1).cs id).getD 15 qs) 27 wkV1_22_6.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_22_7 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S3) (((vd 1).cs id).getD 11 qs) snV1_22_7 27 wkV1_22.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_22_7_0 :
    callOk2 (srcσ wkV1_22_7.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV1_22_7 (((vd 1).cs id).getD 16 qs) 27 wkV1_22_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_22_8 :
    edgeOk2 (srcσ wkV1_22.S4 []) (((vd 1).cs id).getD 11 qs) (((vd 1).cs id).getD 17 qs) 27 wkV1_22.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV1_22_10 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S6) (((vd 1).cs id).getD 11 qs) snV1_22_10 27 wkV1_22.S6 [] = true := by
  decide +kernel

theorem okCV1_22_10_0 :
    callOk2 (srcσ wkV1_22_10.S0 []) [] [] snV1_22_10 (((vd 1).cs id).getD 12 qs) 27 wkV1_22_10.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_0 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S0) (((vd 1).cs id).getD 12 qs) snV1_23_0 27 wkV1_23.S0 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_23_0_0 :
    callOk2 (srcσ wkV1_23_0.S0 [(276, (.reg .r12)), (277, (.lit (.var 905)))]) [] [] snV1_23_0 (((vd 1).cs id).getD 14 qs) 27 wkV1_23_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_1 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S1) (((vd 1).cs id).getD 12 qs) snV1_23_1 27 wkV1_23.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_23_1_0 :
    callOk2 (srcσ wkV1_23_1.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV1_23_1 (((vd 1).cs id).getD 16 qs) 27 wkV1_23_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_2 :
    edgeOk2 (srcσ wkV1_23.S2 []) (((vd 1).cs id).getD 12 qs) (((vd 1).cs id).getD 17 qs) 27 wkV1_23.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV1_23_4 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S3) (((vd 1).cs id).getD 12 qs) snV1_23_4 27 wkV1_23.S3 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_23_4_0 :
    callOk2 (srcσ wkV1_23_4.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV1_23_4 (((vd 1).cs id).getD 15 qs) 27 wkV1_23_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_5 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S1) (((vd 1).cs id).getD 12 qs) snV1_23_5 27 wkV1_23.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_23_5_0 :
    callOk2 (srcσ wkV1_23_5.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV1_23_5 (((vd 1).cs id).getD 16 qs) 27 wkV1_23_5.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_6 :
    edgeOk2 (srcσ wkV1_23.S2 []) (((vd 1).cs id).getD 12 qs) (((vd 1).cs id).getD 17 qs) 27 wkV1_23.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV1_23_8 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S4) (((vd 1).cs id).getD 12 qs) snV1_23_8 27 wkV1_23.S4 [(8, 464, 1448), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_23_8_0 :
    callOk2 (srcσ wkV1_23_8.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snV1_23_8 (((vd 1).cs id).getD 13 qs) 27 wkV1_23_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_9 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S0) (((vd 1).cs id).getD 12 qs) snV1_23_9 27 wkV1_23.S0 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_23_9_0 :
    callOk2 (srcσ wkV1_23_9.S0 [(276, (.reg .r12)), (277, (.lit (.var 905)))]) [] [] snV1_23_9 (((vd 1).cs id).getD 14 qs) 27 wkV1_23_9.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_10 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S1) (((vd 1).cs id).getD 12 qs) snV1_23_10 27 wkV1_23.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_23_10_0 :
    callOk2 (srcσ wkV1_23_10.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV1_23_10 (((vd 1).cs id).getD 16 qs) 27 wkV1_23_10.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_11 :
    edgeOk2 (srcσ wkV1_23.S2 []) (((vd 1).cs id).getD 12 qs) (((vd 1).cs id).getD 17 qs) 27 wkV1_23.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okV1_23_13 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S3) (((vd 1).cs id).getD 12 qs) snV1_23_13 27 wkV1_23.S3 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_23_13_0 :
    callOk2 (srcσ wkV1_23_13.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snV1_23_13 (((vd 1).cs id).getD 15 qs) 27 wkV1_23_13.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_14 :
    edgeOk2 (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S1) (((vd 1).cs id).getD 12 qs) snV1_23_14 27 wkV1_23.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCV1_23_14_0 :
    callOk2 (srcσ wkV1_23_14.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snV1_23_14 (((vd 1).cs id).getD 16 qs) 27 wkV1_23_14.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV1_23_15 :
    edgeOk2 (srcσ wkV1_23.S2 []) (((vd 1).cs id).getD 12 qs) (((vd 1).cs id).getD 17 qs) 27 wkV1_23.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem rspV1_21_S2 : wkV1_21.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV1_21_S5 : wkV1_21.S5.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV1_22_S0 : wkV1_22.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV1_22_S4 : wkV1_22.S4.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV1_23_S2 : wkV1_23.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV1_23_S5 : wkV1_23.S5.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkV1_21_11 : edgeQK (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S7) (((vd 1).cs id).getD 10 qs) snV1_21_11 27 [] = true := by decide +kernel
theorem qkV1_22_10 : edgeQK (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S6) (((vd 1).cs id).getD 11 qs) snV1_22_10 27 [] = true := by decide +kernel

end

/-! ## The `Pool`-writing edges, each checked by `edgeW` (`q_leafPool`) -/

public section

theorem pwV1_21_1 : edgeW (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S1) (((vd 1).cs id).getD 10 qs) snV1_21_1 27 [(26, 544, 548)] = true := by decide +kernel
theorem pwV1_21_3 : edgeW (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S3) (((vd 1).cs id).getD 10 qs) snV1_21_3 27 [(8, 464, 1448), (26, 552, 560), (26, 544, 548)] = true := by decide +kernel
theorem pwV1_21_4 : edgeW (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S4) (((vd 1).cs id).getD 10 qs) snV1_21_4 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_21_5 : edgeW (srcσ wkV1_21.S5 []) (((vd 1).cs id).getD 10 qs) (((vd 1).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_21_7 : edgeW (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S6) (((vd 1).cs id).getD 10 qs) snV1_21_7 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_21_8 : edgeW (snapσ (((vd 1).cs id).getD 10 qs) wkV1_21.S4) (((vd 1).cs id).getD 10 qs) snV1_21_8 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_21_9 : edgeW (srcσ wkV1_21.S5 []) (((vd 1).cs id).getD 10 qs) (((vd 1).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_22_1 : edgeW (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S1) (((vd 1).cs id).getD 11 qs) snV1_22_1 27 [(8, 464, 1448), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_22_2 : edgeW (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S2) (((vd 1).cs id).getD 11 qs) snV1_22_2 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_22_3 : edgeW (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S3) (((vd 1).cs id).getD 11 qs) snV1_22_3 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_22_4 : edgeW (srcσ wkV1_22.S4 []) (((vd 1).cs id).getD 11 qs) (((vd 1).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_22_6 : edgeW (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S5) (((vd 1).cs id).getD 11 qs) snV1_22_6 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_22_7 : edgeW (snapσ (((vd 1).cs id).getD 11 qs) wkV1_22.S3) (((vd 1).cs id).getD 11 qs) snV1_22_7 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_22_8 : edgeW (srcσ wkV1_22.S4 []) (((vd 1).cs id).getD 11 qs) (((vd 1).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_0 : edgeW (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S0) (((vd 1).cs id).getD 12 qs) snV1_23_0 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_1 : edgeW (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S1) (((vd 1).cs id).getD 12 qs) snV1_23_1 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_2 : edgeW (srcσ wkV1_23.S2 []) (((vd 1).cs id).getD 12 qs) (((vd 1).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_4 : edgeW (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S3) (((vd 1).cs id).getD 12 qs) snV1_23_4 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_5 : edgeW (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S1) (((vd 1).cs id).getD 12 qs) snV1_23_5 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_6 : edgeW (srcσ wkV1_23.S2 []) (((vd 1).cs id).getD 12 qs) (((vd 1).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_8 : edgeW (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S4) (((vd 1).cs id).getD 12 qs) snV1_23_8 27 [(8, 464, 1448), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_9 : edgeW (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S0) (((vd 1).cs id).getD 12 qs) snV1_23_9 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_10 : edgeW (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S1) (((vd 1).cs id).getD 12 qs) snV1_23_10 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_11 : edgeW (srcσ wkV1_23.S2 []) (((vd 1).cs id).getD 12 qs) (((vd 1).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_13 : edgeW (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S3) (((vd 1).cs id).getD 12 qs) snV1_23_13 27 [(8, 1440, 1448), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_14 : edgeW (snapσ (((vd 1).cs id).getD 12 qs) wkV1_23.S1) (((vd 1).cs id).getD 12 qs) snV1_23_14 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwV1_23_15 : edgeW (srcσ wkV1_23.S2 []) (((vd 1).cs id).getD 12 qs) (((vd 1).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
