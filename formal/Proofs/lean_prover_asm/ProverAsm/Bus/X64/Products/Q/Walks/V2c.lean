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
# `gkr::prove_products_with`: `Q`'s walks (part 3 of 3, walks 24 to 31), `vertical::message` of tree 2 and its dispatch

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkV2_24 := run code jumpTargets (stops ++ calls) (((vd 2).cs id).getD 13 qs).i (((vd 2).cs id).getD 13 qs).S
@[expose] public section

def snV2_24_0 : Cut2 := snap (((vd 2).cs id).getD 13 qs) wkV2_24.S0 4980

end

sym_walk wkV2_24_0 := run code jumpTargets stops snV2_24_0.i snV2_24_0.S
@[expose] public section

def snV2_24_1 : Cut2 := snap (((vd 2).cs id).getD 13 qs) wkV2_24.S1 4993

end

sym_walk wkV2_24_1 := run code jumpTargets stops snV2_24_1.i snV2_24_1.S
@[expose] public section

def snV2_24_4 : Cut2 := snap (((vd 2).cs id).getD 13 qs) wkV2_24.S3 5040

end

sym_walk wkV2_24_4 := run code jumpTargets stops snV2_24_4.i snV2_24_4.S
@[expose] public section

def snV2_24_5 : Cut2 := snap (((vd 2).cs id).getD 13 qs) wkV2_24.S1 4993

end

sym_walk wkV2_24_5 := run code jumpTargets stops snV2_24_5.i snV2_24_5.S
@[expose] public section

def snV2_24_8 : Cut2 := snap (((vd 2).cs id).getD 13 qs) wkV2_24.S4 4980

end

sym_walk wkV2_24_8 := run code jumpTargets stops snV2_24_8.i snV2_24_8.S
@[expose] public section

def snV2_24_9 : Cut2 := snap (((vd 2).cs id).getD 13 qs) wkV2_24.S5 4993

end

sym_walk wkV2_24_9 := run code jumpTargets stops snV2_24_9.i snV2_24_9.S
@[expose] public section

def snV2_24_12 : Cut2 := snap (((vd 2).cs id).getD 13 qs) wkV2_24.S7 5040

end

sym_walk wkV2_24_12 := run code jumpTargets stops snV2_24_12.i snV2_24_12.S
@[expose] public section

def snV2_24_13 : Cut2 := snap (((vd 2).cs id).getD 13 qs) wkV2_24.S5 4993

end

sym_walk wkV2_24_13 := run code jumpTargets stops snV2_24_13.i snV2_24_13.S
sym_walk wkV2_25 := run code jumpTargets (stops ++ calls) (((vd 2).cs id).getD 14 qs).i (((vd 2).cs id).getD 14 qs).S
@[expose] public section

def snV2_25_0 : Cut2 := snap (((vd 2).cs id).getD 14 qs) wkV2_25.S0 5040

end

sym_walk wkV2_25_0 := run code jumpTargets stops snV2_25_0.i snV2_25_0.S
@[expose] public section

def snV2_25_1 : Cut2 := snap (((vd 2).cs id).getD 14 qs) wkV2_25.S1 4993

end

sym_walk wkV2_25_1 := run code jumpTargets stops snV2_25_1.i snV2_25_1.S
@[expose] public section

def snV2_25_4 : Cut2 := snap (((vd 2).cs id).getD 14 qs) wkV2_25.S1 4993

end

sym_walk wkV2_25_4 := run code jumpTargets stops snV2_25_4.i snV2_25_4.S
sym_walk wkV2_26 := run code jumpTargets stops (((vd 2).cs id).getD 15 qs).i (((vd 2).cs id).getD 15 qs).S
sym_walk wkV2_27 := run code jumpTargets stops (((vd 2).cs id).getD 16 qs).i (((vd 2).cs id).getD 16 qs).S
sym_walk wkV2_28 := run code jumpTargets stops (((vd 2).cs id).getD 17 qs).i (((vd 2).cs id).getD 17 qs).S
sym_walk wkV2_29 := run code jumpTargets stops (((vd 2).cs id).getD 18 qs).i (((vd 2).cs id).getD 18 qs).S
sym_walk wkV2_30 := run code jumpTargets stops (((vd 2).cs id).getD 19 qs).i (((vd 2).cs id).getD 19 qs).S
sym_walk wkV2_31 := run code jumpTargets (stops ++ calls) (((vd 2).cs id).getD 20 qs).i (((vd 2).cs id).getD 20 qs).S
@[expose] public section

def snV2_31_0 : Cut2 := snap (((vd 2).cs id).getD 20 qs) wkV2_31.S0 4919

end

sym_walk wkV2_31_0 := run code jumpTargets stops snV2_31_0.i snV2_31_0.S
@[expose] public section

def snV2_31_5 : Cut2 := snap (((vd 2).cs id).getD 20 qs) wkV2_31.S5 4912

end

sym_walk wkV2_31_5 := run code jumpTargets stops snV2_31_5.i snV2_31_5.S

public section

theorem okV2_24_0 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S0) (((vd 2).cs id).getD 13 qs) snV2_24_0 27 wkV2_24.S0 [(8, 1440, 1448), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV2_24_0_0 :
    callOk2 (srcσ wkV2_24_0.S0 []) [] [] snV2_24_0 (((vd 2).cs id).getD 14 qs) 27 wkV2_24_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_24_1 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S1) (((vd 2).cs id).getD 13 qs) snV2_24_1 27 wkV2_24.S1 [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV2_24_1_0 :
    callOk2 (srcσ wkV2_24_1.S0 []) [] [] snV2_24_1 (((vd 2).cs id).getD 16 qs) 27 wkV2_24_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_24_2 :
    edgeOk2 (srcσ wkV2_24.S2 []) (((vd 2).cs id).getD 13 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_24.S2
      [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okV2_24_4 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S3) (((vd 2).cs id).getD 13 qs) snV2_24_4 27 wkV2_24.S3 [(8, 1440, 1448), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV2_24_4_0 :
    callOk2 (srcσ wkV2_24_4.S0 []) [] [] snV2_24_4 (((vd 2).cs id).getD 15 qs) 27 wkV2_24_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_24_5 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S1) (((vd 2).cs id).getD 13 qs) snV2_24_5 27 wkV2_24.S1 [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okCV2_24_5_0 :
    callOk2 (srcσ wkV2_24_5.S0 []) [] [] snV2_24_5 (((vd 2).cs id).getD 16 qs) 27 wkV2_24_5.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_24_6 :
    edgeOk2 (srcσ wkV2_24.S2 []) (((vd 2).cs id).getD 13 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_24.S2
      [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okV2_24_8 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S4) (((vd 2).cs id).getD 13 qs) snV2_24_8 27 wkV2_24.S4 [(8, 1440, 1448), (26, 544, 549)] = true := by
  decide +kernel

theorem okCV2_24_8_0 :
    callOk2 (srcσ wkV2_24_8.S0 []) [] [] snV2_24_8 (((vd 2).cs id).getD 14 qs) 27 wkV2_24_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_24_9 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S5) (((vd 2).cs id).getD 13 qs) snV2_24_9 27 wkV2_24.S5 [(26, 536, 549)] = true := by
  decide +kernel

theorem okCV2_24_9_0 :
    callOk2 (srcσ wkV2_24_9.S0 []) [] [] snV2_24_9 (((vd 2).cs id).getD 16 qs) 27 wkV2_24_9.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_24_10 :
    edgeOk2 (srcσ wkV2_24.S6 []) (((vd 2).cs id).getD 13 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_24.S6
      [(26, 536, 549)] = true := by
  decide +kernel

theorem okV2_24_12 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S7) (((vd 2).cs id).getD 13 qs) snV2_24_12 27 wkV2_24.S7 [(8, 1440, 1448), (26, 544, 549)] = true := by
  decide +kernel

theorem okCV2_24_12_0 :
    callOk2 (srcσ wkV2_24_12.S0 []) [] [] snV2_24_12 (((vd 2).cs id).getD 15 qs) 27 wkV2_24_12.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_24_13 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S5) (((vd 2).cs id).getD 13 qs) snV2_24_13 27 wkV2_24.S5 [(26, 536, 549)] = true := by
  decide +kernel

theorem okCV2_24_13_0 :
    callOk2 (srcσ wkV2_24_13.S0 []) [] [] snV2_24_13 (((vd 2).cs id).getD 16 qs) 27 wkV2_24_13.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_24_14 :
    edgeOk2 (srcσ wkV2_24.S6 []) (((vd 2).cs id).getD 13 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_24.S6
      [(26, 536, 549)] = true := by
  decide +kernel

theorem okV2_25_0 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 14 qs) wkV2_25.S0) (((vd 2).cs id).getD 14 qs) snV2_25_0 27 wkV2_25.S0 [(8, 1440, 1448)] = true := by
  decide +kernel

theorem okCV2_25_0_0 :
    callOk2 (srcσ wkV2_25_0.S0 []) [] [] snV2_25_0 (((vd 2).cs id).getD 15 qs) 27 wkV2_25_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_25_1 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 14 qs) wkV2_25.S1) (((vd 2).cs id).getD 14 qs) snV2_25_1 27 wkV2_25.S1 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCV2_25_1_0 :
    callOk2 (srcσ wkV2_25_1.S0 []) [] [] snV2_25_1 (((vd 2).cs id).getD 16 qs) 27 wkV2_25_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_25_2 :
    edgeOk2 (srcσ wkV2_25.S2 []) (((vd 2).cs id).getD 14 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_25.S2
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okV2_25_4 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 14 qs) wkV2_25.S1) (((vd 2).cs id).getD 14 qs) snV2_25_4 27 wkV2_25.S1 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCV2_25_4_0 :
    callOk2 (srcσ wkV2_25_4.S0 []) [] [] snV2_25_4 (((vd 2).cs id).getD 16 qs) 27 wkV2_25_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_25_5 :
    edgeOk2 (srcσ wkV2_25.S2 []) (((vd 2).cs id).getD 14 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_25.S2
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okCV2_26_0 :
    callOk2 (srcσ wkV2_26.S0 []) [] [] (((vd 2).cs id).getD 15 qs) (((vd 2).cs id).getD 16 qs) 27 wkV2_26.S0
      [(9, 0, 8), (26, 536, 540)] [] [] = true := by
  decide +kernel

theorem okV2_26_1 :
    edgeOk2 (srcσ wkV2_26.S1 []) (((vd 2).cs id).getD 15 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_26.S1
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okCV2_26_3 :
    callOk2 (srcσ wkV2_26.S2 []) [] [] (((vd 2).cs id).getD 15 qs) (((vd 2).cs id).getD 16 qs) 27 wkV2_26.S2
      [(9, 0, 8), (26, 536, 541)] [] [] = true := by
  decide +kernel

theorem okV2_26_4 :
    edgeOk2 (srcσ wkV2_26.S3 []) (((vd 2).cs id).getD 15 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_26.S3
      [(26, 536, 541)] = true := by
  decide +kernel

theorem okV2_27_0 :
    edgeOk2 (srcσ wkV2_27.S0 []) (((vd 2).cs id).getD 16 qs) (((vd 2).cs id).getD 17 qs) 27 wkV2_27.S0
      [] = true := by
  decide +kernel

theorem okV2_28_0 :
    edgeOk2 (srcσ wkV2_28.S0 [(260, (.word 128))]) (((vd 2).cs id).getD 17 qs) (((vd 2).cs id).getD 19 qs) 27 wkV2_28.S0
      [(8, 128, 1184), (24, 0, 1)] = true := by
  decide +kernel

theorem okCV2_28_1 :
    callOk2 (srcσ wkV2_28.S1 [(260, (.reg .rbx))]) [] [] (((vd 2).cs id).getD 17 qs) (((vd 2).cs id).getD 19 qs) 27 wkV2_28.S1
      [(9, 0, 8), (8, 128, 1184), (24, 0, 1)] [] [] = true := by
  decide +kernel

theorem okV2_28_2 :
    edgeOk2 (srcσ wkV2_28.S2 [(239, (.reg .r12)), (240, (.reg .rcx)), (206, (.reg .rbx)), (207, (.reg .r10)), (208, (.reg .rdi)), (210, (.reg .r11)), (211, (.reg .r9)), (212, (.reg .rdx)), (214, (.reg .r8)), (215, (.reg .r14)), (216, (.reg .rsi)), (217, (.reg .r15)), (209, (.word 160)), (213, (.word 128)), (241, (.lit (.bin .add .W64 (.var 645) (.lit 0))))]) (((vd 2).cs id).getD 17 qs) (((vd 2).cs id).getD 18 qs) 27 wkV2_28.S2
      [(8, 128, 168), (24, 0, 1)] = true := by
  decide +kernel

theorem okV2_29_0 :
    edgeOk2 (srcσ wkV2_29.S0 [(260, (.word 128))]) (((vd 2).cs id).getD 18 qs) (((vd 2).cs id).getD 19 qs) 27 wkV2_29.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okCV2_29_1 :
    callOk2 (srcσ wkV2_29.S1 [(260, (.lit (.var 213)))]) [] [] (((vd 2).cs id).getD 18 qs) (((vd 2).cs id).getD 19 qs) 27 wkV2_29.S1
      [(9, 0, 8), (8, 1088, 1184)] [] [] = true := by
  decide +kernel

theorem okV2_29_2 :
    edgeOk2 (srcσ wkV2_29.S2 [(239, (.reg .r12))]) (((vd 2).cs id).getD 18 qs) (((vd 2).cs id).getD 18 qs) 28 wkV2_29.S2
      [] = true := by
  decide +kernel

theorem okV2_29_3 :
    edgeOk2 (srcσ wkV2_29.S3 [(260, (.word 128))]) (((vd 2).cs id).getD 18 qs) (((vd 2).cs id).getD 19 qs) 27 wkV2_29.S3
      [(8, 128, 1184)] = true := by
  decide +kernel

theorem okCV2_29_4 :
    callOk2 (srcσ wkV2_29.S4 [(260, (.lit (.bin .xor .W64 (.load 27 80 8) (.var 213))))]) [] [] (((vd 2).cs id).getD 18 qs) (((vd 2).cs id).getD 19 qs) 27 wkV2_29.S4
      [(9, 0, 8), (8, 128, 1184)] [] [] = true := by
  decide +kernel

theorem okV2_29_5 :
    edgeOk2 (srcσ wkV2_29.S5 [(239, (.reg .r12)), (206, (.reg .rbx)), (207, (.reg .r10)), (208, (.reg .rdi)), (210, (.reg .r11)), (211, (.reg .r9)), (212, (.reg .rdx)), (214, (.reg .r8)), (215, (.reg .r14)), (216, (.reg .rsi)), (217, (.reg .r15)), (209, (.word 160)), (213, (.word 128))]) (((vd 2).cs id).getD 18 qs) (((vd 2).cs id).getD 18 qs) 28 wkV2_29.S5
      [(8, 128, 168)] = true := by
  decide +kernel

theorem okV2_30_0 :
    edgeOk2 (srcσ wkV2_30.S0 []) (((vd 2).cs id).getD 19 qs) (tn 2) 26 wkV2_30.S0
      [] = true := by
  decide +kernel

theorem okV2_31_0 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 20 qs) wkV2_31.S0) (((vd 2).cs id).getD 20 qs) snV2_31_0 27 wkV2_31.S0 [(8, 160, 168), (26, 536, 540)] = true := by
  decide +kernel

theorem okCV2_31_0_0 :
    callOk2 (srcσ wkV2_31_0.S0 []) [] [] snV2_31_0 (((vd 2).cs id).getD 4 qs) 27 wkV2_31_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okV2_31_3 :
    edgeOk2 (srcσ wkV2_31.S3 [(269, (.reg .r12)), (270, (.reg .r14)), (271, (.reg .rbx)), (268, (.lit (.lit 0))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) (((vd 2).cs id).getD 20 qs) (((vd 2).cs id).getD 6 qs) 27 wkV2_31.S3
      [(26, 0, 540), (8, 40, 168)] = true := by
  decide +kernel

theorem okV2_31_4 :
    edgeOk2 (srcσ wkV2_31.S4 [(268, (.lit (.lit 0)))]) (((vd 2).cs id).getD 20 qs) (((vd 2).cs id).getD 5 qs) 27 wkV2_31.S4
      [(26, 0, 540), (8, 40, 168)] = true := by
  decide +kernel

theorem okV2_31_5 :
    edgeOk2 (snapσ (((vd 2).cs id).getD 20 qs) wkV2_31.S5) (((vd 2).cs id).getD 20 qs) snV2_31_5 27 wkV2_31.S5 [(8, 160, 168)] = true := by
  decide +kernel

theorem okCV2_31_5_0 :
    callOk2 (srcσ wkV2_31_5.S0 []) [] [] snV2_31_5 (((vd 2).cs id).getD 3 qs) 27 wkV2_31_5.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

end

/-! ## RSP at the panics: the local area's base (`q_leafPanic`) -/

public section

theorem rspV2_24_S2 : wkV2_24.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_24_S6 : wkV2_24.S6.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_25_S2 : wkV2_25.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_26_S1 : wkV2_26.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_26_S3 : wkV2_26.S3.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_27_S0 : wkV2_27.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_31_S1 : wkV2_31.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspV2_31_S2 : wkV2_31.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkV2_25_0 : edgeQK (snapσ (((vd 2).cs id).getD 14 qs) wkV2_25.S0) (((vd 2).cs id).getD 14 qs) snV2_25_0 27 [(8, 1440, 1448)] = true := by decide +kernel
theorem qkV2_31_5 : edgeQK (snapσ (((vd 2).cs id).getD 20 qs) wkV2_31.S5) (((vd 2).cs id).getD 20 qs) snV2_31_5 27 [(8, 160, 168)] = true := by decide +kernel

end

/-! ## The `Pool`-writing edges, each checked by `edgeW` (`q_leafPool`) -/

public section

theorem pwV2_24_0 : edgeW (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S0) (((vd 2).cs id).getD 13 qs) snV2_24_0 27 [(8, 1440, 1448), (26, 544, 548)] = true := by decide +kernel
theorem pwV2_24_1 : edgeW (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S1) (((vd 2).cs id).getD 13 qs) snV2_24_1 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwV2_24_2 : edgeW (srcσ wkV2_24.S2 []) (((vd 2).cs id).getD 13 qs) (((vd 2).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwV2_24_4 : edgeW (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S3) (((vd 2).cs id).getD 13 qs) snV2_24_4 27 [(8, 1440, 1448), (26, 544, 548)] = true := by decide +kernel
theorem pwV2_24_5 : edgeW (snapσ (((vd 2).cs id).getD 13 qs) wkV2_24.S1) (((vd 2).cs id).getD 13 qs) snV2_24_5 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwV2_24_6 : edgeW (srcσ wkV2_24.S2 []) (((vd 2).cs id).getD 13 qs) (((vd 2).cs id).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwV2_25_1 : edgeW (snapσ (((vd 2).cs id).getD 14 qs) wkV2_25.S1) (((vd 2).cs id).getD 14 qs) snV2_25_1 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV2_25_2 : edgeW (srcσ wkV2_25.S2 []) (((vd 2).cs id).getD 14 qs) (((vd 2).cs id).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV2_25_4 : edgeW (snapσ (((vd 2).cs id).getD 14 qs) wkV2_25.S1) (((vd 2).cs id).getD 14 qs) snV2_25_4 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV2_25_5 : edgeW (srcσ wkV2_25.S2 []) (((vd 2).cs id).getD 14 qs) (((vd 2).cs id).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV2_26_1 : edgeW (srcσ wkV2_26.S1 []) (((vd 2).cs id).getD 15 qs) (((vd 2).cs id).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwV2_31_0 : edgeW (snapσ (((vd 2).cs id).getD 20 qs) wkV2_31.S0) (((vd 2).cs id).getD 20 qs) snV2_31_0 27 [(8, 160, 168), (26, 536, 540)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
