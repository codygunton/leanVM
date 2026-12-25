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
# `gkr::prove_products_with`: `Q`'s walks (part 2 of 3, walks 19 to 24), `round_message_scalar` of tree 1 and its dispatch

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkSc1_19 := run code jumpTargets stops ((sdCs 1).getD 7 qs).i ((sdCs 1).getD 7 qs).S
sym_walk wkSc1_20 := run code jumpTargets stops ((sdCs 1).getD 8 qs).i ((sdCs 1).getD 8 qs).S
sym_walk wkSc1_21 := run code jumpTargets (stops ++ calls) ((sdCs 1).getD 9 qs).i ((sdCs 1).getD 9 qs).S
@[expose] public section

def snSc1_21_0 : Cut2 := snap ((sdCs 1).getD 9 qs) wkSc1_21.S0 4966

end

sym_walk wkSc1_21_0 := run code jumpTargets stops snSc1_21_0.i snSc1_21_0.S
@[expose] public section

def snSc1_21_2 : Cut2 := snap ((sdCs 1).getD 9 qs) wkSc1_21.S2 5050

end

sym_walk wkSc1_21_2 := run code jumpTargets stops snSc1_21_2.i snSc1_21_2.S
@[expose] public section

def snSc1_21_3 : Cut2 := snap ((sdCs 1).getD 9 qs) wkSc1_21.S3 5020

end

sym_walk wkSc1_21_3 := run code jumpTargets stops snSc1_21_3.i snSc1_21_3.S
@[expose] public section

def snSc1_21_6 : Cut2 := snap ((sdCs 1).getD 9 qs) wkSc1_21.S5 5060

end

sym_walk wkSc1_21_6 := run code jumpTargets stops snSc1_21_6.i snSc1_21_6.S
@[expose] public section

def snSc1_21_7 : Cut2 := snap ((sdCs 1).getD 9 qs) wkSc1_21.S3 5020

end

sym_walk wkSc1_21_7 := run code jumpTargets stops snSc1_21_7.i snSc1_21_7.S
@[expose] public section

def snSc1_21_10 : Cut2 := snap ((sdCs 1).getD 9 qs) wkSc1_21.S6 4960

end

sym_walk wkSc1_21_10 := run code jumpTargets stops snSc1_21_10.i snSc1_21_10.S
sym_walk wkSc1_22 := run code jumpTargets (stops ++ calls) ((sdCs 1).getD 10 qs).i ((sdCs 1).getD 10 qs).S
@[expose] public section

def snSc1_22_1 : Cut2 := snap ((sdCs 1).getD 10 qs) wkSc1_22.S1 4966

end

sym_walk wkSc1_22_1 := run code jumpTargets stops snSc1_22_1.i snSc1_22_1.S
@[expose] public section

def snSc1_22_3 : Cut2 := snap ((sdCs 1).getD 10 qs) wkSc1_22.S3 5050

end

sym_walk wkSc1_22_3 := run code jumpTargets stops snSc1_22_3.i snSc1_22_3.S
@[expose] public section

def snSc1_22_4 : Cut2 := snap ((sdCs 1).getD 10 qs) wkSc1_22.S4 5020

end

sym_walk wkSc1_22_4 := run code jumpTargets stops snSc1_22_4.i snSc1_22_4.S
@[expose] public section

def snSc1_22_7 : Cut2 := snap ((sdCs 1).getD 10 qs) wkSc1_22.S6 5060

end

sym_walk wkSc1_22_7 := run code jumpTargets stops snSc1_22_7.i snSc1_22_7.S
@[expose] public section

def snSc1_22_8 : Cut2 := snap ((sdCs 1).getD 10 qs) wkSc1_22.S4 5020

end

sym_walk wkSc1_22_8 := run code jumpTargets stops snSc1_22_8.i snSc1_22_8.S
@[expose] public section

def snSc1_22_11 : Cut2 := snap ((sdCs 1).getD 10 qs) wkSc1_22.S7 4960

end

sym_walk wkSc1_22_11 := run code jumpTargets stops snSc1_22_11.i snSc1_22_11.S
sym_walk wkSc1_23 := run code jumpTargets (stops ++ calls) ((sdCs 1).getD 11 qs).i ((sdCs 1).getD 11 qs).S
@[expose] public section

def snSc1_23_1 : Cut2 := snap ((sdCs 1).getD 11 qs) wkSc1_23.S1 5050

end

sym_walk wkSc1_23_1 := run code jumpTargets stops snSc1_23_1.i snSc1_23_1.S
@[expose] public section

def snSc1_23_2 : Cut2 := snap ((sdCs 1).getD 11 qs) wkSc1_23.S2 5007

end

sym_walk wkSc1_23_2 := run code jumpTargets stops snSc1_23_2.i snSc1_23_2.S
@[expose] public section

def snSc1_23_3 : Cut2 := snap ((sdCs 1).getD 11 qs) wkSc1_23.S3 5020

end

sym_walk wkSc1_23_3 := run code jumpTargets stops snSc1_23_3.i snSc1_23_3.S
@[expose] public section

def snSc1_23_6 : Cut2 := snap ((sdCs 1).getD 11 qs) wkSc1_23.S5 5060

end

sym_walk wkSc1_23_6 := run code jumpTargets stops snSc1_23_6.i snSc1_23_6.S
@[expose] public section

def snSc1_23_7 : Cut2 := snap ((sdCs 1).getD 11 qs) wkSc1_23.S3 5020

end

sym_walk wkSc1_23_7 := run code jumpTargets stops snSc1_23_7.i snSc1_23_7.S
@[expose] public section

def snSc1_23_10 : Cut2 := snap ((sdCs 1).getD 11 qs) wkSc1_23.S6 4966

end

sym_walk wkSc1_23_10 := run code jumpTargets stops snSc1_23_10.i snSc1_23_10.S
sym_walk wkSc1_24 := run code jumpTargets (stops ++ calls) ((sdCs 1).getD 12 qs).i ((sdCs 1).getD 12 qs).S
@[expose] public section

def snSc1_24_0 : Cut2 := snap ((sdCs 1).getD 12 qs) wkSc1_24.S0 5007

end

sym_walk wkSc1_24_0 := run code jumpTargets stops snSc1_24_0.i snSc1_24_0.S
@[expose] public section

def snSc1_24_1 : Cut2 := snap ((sdCs 1).getD 12 qs) wkSc1_24.S1 5020

end

sym_walk wkSc1_24_1 := run code jumpTargets stops snSc1_24_1.i snSc1_24_1.S
@[expose] public section

def snSc1_24_4 : Cut2 := snap ((sdCs 1).getD 12 qs) wkSc1_24.S3 5060

end

sym_walk wkSc1_24_4 := run code jumpTargets stops snSc1_24_4.i snSc1_24_4.S
@[expose] public section

def snSc1_24_5 : Cut2 := snap ((sdCs 1).getD 12 qs) wkSc1_24.S1 5020

end

sym_walk wkSc1_24_5 := run code jumpTargets stops snSc1_24_5.i snSc1_24_5.S
@[expose] public section

def snSc1_24_8 : Cut2 := snap ((sdCs 1).getD 12 qs) wkSc1_24.S4 5050

end

sym_walk wkSc1_24_8 := run code jumpTargets stops snSc1_24_8.i snSc1_24_8.S
@[expose] public section

def snSc1_24_9 : Cut2 := snap ((sdCs 1).getD 12 qs) wkSc1_24.S0 5007

end

sym_walk wkSc1_24_9 := run code jumpTargets stops snSc1_24_9.i snSc1_24_9.S
@[expose] public section

def snSc1_24_10 : Cut2 := snap ((sdCs 1).getD 12 qs) wkSc1_24.S1 5020

end

sym_walk wkSc1_24_10 := run code jumpTargets stops snSc1_24_10.i snSc1_24_10.S
@[expose] public section

def snSc1_24_13 : Cut2 := snap ((sdCs 1).getD 12 qs) wkSc1_24.S3 5060

end

sym_walk wkSc1_24_13 := run code jumpTargets stops snSc1_24_13.i snSc1_24_13.S
@[expose] public section

def snSc1_24_14 : Cut2 := snap ((sdCs 1).getD 12 qs) wkSc1_24.S1 5020

end

sym_walk wkSc1_24_14 := run code jumpTargets stops snSc1_24_14.i snSc1_24_14.S
public section

theorem okSc1_19_0 :
    edgeOk2 (srcσ wkSc1_19.S0 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 7 qs) ((sdCs 1).getD 5 qs) 27 wkSc1_19.S0
      [] = true := by
  decide +kernel

theorem okSc1_19_1 :
    edgeOk2 (srcσ wkSc1_19.S0 [(270, (.reg .rbx)), (268, (.lit (.var 268))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.var 269) (.bin .add .W64 (.lit 24) (.var 270))) (.lit 24))))]) ((sdCs 1).getD 7 qs) ((sdCs 1).getD 6 qs) 27 wkSc1_19.S0
      [] = true := by
  decide +kernel

theorem okSc1_20_0 :
    edgeOk2 (srcσ wkSc1_20.S0 [(274, (.reg .rax)), (268, (.lit (.var 268)))]) ((sdCs 1).getD 8 qs) ((sdCs 1).getD 9 qs) 27 wkSc1_20.S0
      [] = true := by
  decide +kernel

theorem okSc1_21_0 :
    edgeOk2 (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S0) ((sdCs 1).getD 9 qs) snSc1_21_0 27 wkSc1_21.S0 [(26, 544, 548), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc1_21_0_0 :
    callOk2 (srcσ wkSc1_21_0.S0 []) [] [] snSc1_21_0 ((sdCs 1).getD 12 qs) 27 wkSc1_21_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_21_2 :
    edgeOk2 (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S2) ((sdCs 1).getD 9 qs) snSc1_21_2 27 wkSc1_21.S2 [(8, 128, 344), (26, 552, 560), (26, 544, 548), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc1_21_2_0 :
    callOk2 (srcσ wkSc1_21_2.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snSc1_21_2 ((sdCs 1).getD 13 qs) 27 wkSc1_21_2.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_21_3 :
    edgeOk2 (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S3) ((sdCs 1).getD 9 qs) snSc1_21_3 27 wkSc1_21.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc1_21_3_0 :
    callOk2 (srcσ wkSc1_21_3.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_21_3 ((sdCs 1).getD 16 qs) 27 wkSc1_21_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_21_4 :
    edgeOk2 (srcσ wkSc1_21.S4 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 9 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_21.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okSc1_21_6 :
    edgeOk2 (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S5) ((sdCs 1).getD 9 qs) snSc1_21_6 27 wkSc1_21.S5 [(8, 128, 136), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc1_21_6_0 :
    callOk2 (srcσ wkSc1_21_6.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc1_21_6 ((sdCs 1).getD 15 qs) 27 wkSc1_21_6.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_21_7 :
    edgeOk2 (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S3) ((sdCs 1).getD 9 qs) snSc1_21_7 27 wkSc1_21.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okCSc1_21_7_0 :
    callOk2 (srcσ wkSc1_21_7.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_21_7 ((sdCs 1).getD 16 qs) 27 wkSc1_21_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_21_8 :
    edgeOk2 (srcσ wkSc1_21.S4 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 9 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_21.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by
  decide +kernel

theorem okSc1_21_10 :
    edgeOk2 (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S6) ((sdCs 1).getD 9 qs) snSc1_21_10 27 wkSc1_21.S6 [(26, 256, 264)] = true := by
  decide +kernel

theorem okCSc1_21_10_0 :
    callOk2 (srcσ wkSc1_21_10.S0 []) [] [] snSc1_21_10 ((sdCs 1).getD 11 qs) 27 wkSc1_21_10.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

theorem okSc1_21_11 :
    edgeOk2 (srcσ wkSc1_21.S7 [(275, (.reg .rax)), (268, (.lit (.var 268)))]) ((sdCs 1).getD 9 qs) ((sdCs 1).getD 10 qs) 27 wkSc1_21.S7
      [(26, 256, 264)] = true := by
  decide +kernel

theorem okSc1_21_12 :
    edgeOk2 (srcσ wkSc1_21.S8 [(274, (.reg .rax)), (268, (.lit (.var 268)))]) ((sdCs 1).getD 9 qs) ((sdCs 1).getD 9 qs) 27 wkSc1_21.S8
      [] = true := by
  decide +kernel

theorem okSc1_22_0 :
    edgeOk2 (srcσ wkSc1_22.S0 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 10 qs) ((sdCs 1).getD 10 qs) 27 wkSc1_22.S0
      [] = true := by
  decide +kernel

theorem okSc1_22_1 :
    edgeOk2 (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S1) ((sdCs 1).getD 10 qs) snSc1_22_1 27 wkSc1_22.S1 [(26, 544, 548)] = true := by
  decide +kernel

theorem okCSc1_22_1_0 :
    callOk2 (srcσ wkSc1_22_1.S0 []) [] [] snSc1_22_1 ((sdCs 1).getD 12 qs) 27 wkSc1_22_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_22_3 :
    edgeOk2 (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S3) ((sdCs 1).getD 10 qs) snSc1_22_3 27 wkSc1_22.S3 [(8, 128, 344), (26, 552, 560), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc1_22_3_0 :
    callOk2 (srcσ wkSc1_22_3.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snSc1_22_3 ((sdCs 1).getD 13 qs) 27 wkSc1_22_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_22_4 :
    edgeOk2 (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S4) ((sdCs 1).getD 10 qs) snSc1_22_4 27 wkSc1_22.S4 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_22_4_0 :
    callOk2 (srcσ wkSc1_22_4.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_22_4 ((sdCs 1).getD 16 qs) 27 wkSc1_22_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_22_5 :
    edgeOk2 (srcσ wkSc1_22.S5 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 10 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_22.S5
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc1_22_7 :
    edgeOk2 (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S6) ((sdCs 1).getD 10 qs) snSc1_22_7 27 wkSc1_22.S6 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_22_7_0 :
    callOk2 (srcσ wkSc1_22_7.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc1_22_7 ((sdCs 1).getD 15 qs) 27 wkSc1_22_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_22_8 :
    edgeOk2 (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S4) ((sdCs 1).getD 10 qs) snSc1_22_8 27 wkSc1_22.S4 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_22_8_0 :
    callOk2 (srcσ wkSc1_22_8.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_22_8 ((sdCs 1).getD 16 qs) 27 wkSc1_22_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_22_9 :
    edgeOk2 (srcσ wkSc1_22.S5 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 10 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_22.S5
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc1_22_11 :
    edgeOk2 (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S7) ((sdCs 1).getD 10 qs) snSc1_22_11 27 wkSc1_22.S7 [] = true := by
  decide +kernel

theorem okCSc1_22_11_0 :
    callOk2 (srcσ wkSc1_22_11.S0 []) [] [] snSc1_22_11 ((sdCs 1).getD 11 qs) 27 wkSc1_22_11.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

theorem okSc1_23_1 :
    edgeOk2 (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S1) ((sdCs 1).getD 11 qs) snSc1_23_1 27 wkSc1_23.S1 [(8, 128, 344), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_23_1_0 :
    callOk2 (srcσ wkSc1_23_1.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snSc1_23_1 ((sdCs 1).getD 13 qs) 27 wkSc1_23_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_23_2 :
    edgeOk2 (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S2) ((sdCs 1).getD 11 qs) snSc1_23_2 27 wkSc1_23.S2 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_23_2_0 :
    callOk2 (srcσ wkSc1_23_2.S0 [(276, (.reg .r12)), (277, (.lit (.var 906)))]) [] [] snSc1_23_2 ((sdCs 1).getD 14 qs) 27 wkSc1_23_2.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_23_3 :
    edgeOk2 (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S3) ((sdCs 1).getD 11 qs) snSc1_23_3 27 wkSc1_23.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_23_3_0 :
    callOk2 (srcσ wkSc1_23_3.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_23_3 ((sdCs 1).getD 16 qs) 27 wkSc1_23_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_23_4 :
    edgeOk2 (srcσ wkSc1_23.S4 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 11 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_23.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc1_23_6 :
    edgeOk2 (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S5) ((sdCs 1).getD 11 qs) snSc1_23_6 27 wkSc1_23.S5 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_23_6_0 :
    callOk2 (srcσ wkSc1_23_6.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc1_23_6 ((sdCs 1).getD 15 qs) 27 wkSc1_23_6.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_23_7 :
    edgeOk2 (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S3) ((sdCs 1).getD 11 qs) snSc1_23_7 27 wkSc1_23.S3 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_23_7_0 :
    callOk2 (srcσ wkSc1_23_7.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_23_7 ((sdCs 1).getD 16 qs) 27 wkSc1_23_7.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_23_8 :
    edgeOk2 (srcσ wkSc1_23.S4 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 11 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_23.S4
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc1_23_10 :
    edgeOk2 (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S6) ((sdCs 1).getD 11 qs) snSc1_23_10 27 wkSc1_23.S6 [] = true := by
  decide +kernel

theorem okCSc1_23_10_0 :
    callOk2 (srcσ wkSc1_23_10.S0 []) [] [] snSc1_23_10 ((sdCs 1).getD 12 qs) 27 wkSc1_23_10.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_0 :
    edgeOk2 (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S0) ((sdCs 1).getD 12 qs) snSc1_24_0 27 wkSc1_24.S0 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_24_0_0 :
    callOk2 (srcσ wkSc1_24_0.S0 [(276, (.reg .r12)), (277, (.lit (.var 906)))]) [] [] snSc1_24_0 ((sdCs 1).getD 14 qs) 27 wkSc1_24_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_1 :
    edgeOk2 (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S1) ((sdCs 1).getD 12 qs) snSc1_24_1 27 wkSc1_24.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_24_1_0 :
    callOk2 (srcσ wkSc1_24_1.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_24_1 ((sdCs 1).getD 16 qs) 27 wkSc1_24_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_2 :
    edgeOk2 (srcσ wkSc1_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 12 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_24.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc1_24_4 :
    edgeOk2 (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S3) ((sdCs 1).getD 12 qs) snSc1_24_4 27 wkSc1_24.S3 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_24_4_0 :
    callOk2 (srcσ wkSc1_24_4.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc1_24_4 ((sdCs 1).getD 15 qs) 27 wkSc1_24_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_5 :
    edgeOk2 (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S1) ((sdCs 1).getD 12 qs) snSc1_24_5 27 wkSc1_24.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_24_5_0 :
    callOk2 (srcσ wkSc1_24_5.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_24_5 ((sdCs 1).getD 16 qs) 27 wkSc1_24_5.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_6 :
    edgeOk2 (srcσ wkSc1_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 12 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_24.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc1_24_8 :
    edgeOk2 (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S4) ((sdCs 1).getD 12 qs) snSc1_24_8 27 wkSc1_24.S4 [(8, 128, 344), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_24_8_0 :
    callOk2 (srcσ wkSc1_24_8.S0 [(277, (.reg .rdi)), (276, (.reg .rcx))]) [] [] snSc1_24_8 ((sdCs 1).getD 13 qs) 27 wkSc1_24_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_9 :
    edgeOk2 (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S0) ((sdCs 1).getD 12 qs) snSc1_24_9 27 wkSc1_24.S0 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_24_9_0 :
    callOk2 (srcσ wkSc1_24_9.S0 [(276, (.reg .r12)), (277, (.lit (.var 906)))]) [] [] snSc1_24_9 ((sdCs 1).getD 14 qs) 27 wkSc1_24_9.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_10 :
    edgeOk2 (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S1) ((sdCs 1).getD 12 qs) snSc1_24_10 27 wkSc1_24.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_24_10_0 :
    callOk2 (srcσ wkSc1_24_10.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_24_10 ((sdCs 1).getD 16 qs) 27 wkSc1_24_10.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_11 :
    edgeOk2 (srcσ wkSc1_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 12 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_24.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okSc1_24_13 :
    edgeOk2 (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S3) ((sdCs 1).getD 12 qs) snSc1_24_13 27 wkSc1_24.S3 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_24_13_0 :
    callOk2 (srcσ wkSc1_24_13.S0 [(276, (.reg .rcx)), (277, (.reg .rdi))]) [] [] snSc1_24_13 ((sdCs 1).getD 15 qs) 27 wkSc1_24_13.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_14 :
    edgeOk2 (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S1) ((sdCs 1).getD 12 qs) snSc1_24_14 27 wkSc1_24.S1 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem okCSc1_24_14_0 :
    callOk2 (srcσ wkSc1_24_14.S0 [(276, (.reg .r12)), (277, (.reg .r15))]) [] [] snSc1_24_14 ((sdCs 1).getD 16 qs) 27 wkSc1_24_14.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc1_24_15 :
    edgeOk2 (srcσ wkSc1_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 12 qs) ((sdCs 1).getD 17 qs) 27 wkSc1_24.S2
      [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by
  decide +kernel

theorem rspSc1_21_S1 : wkSc1_21.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc1_21_S4 : wkSc1_21.S4.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc1_22_S2 : wkSc1_22.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc1_22_S5 : wkSc1_22.S5.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc1_23_S0 : wkSc1_23.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc1_23_S4 : wkSc1_23.S4.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc1_24_S2 : wkSc1_24.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc1_24_S5 : wkSc1_24.S5.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkSc1_22_11 : edgeQK (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S7) ((sdCs 1).getD 10 qs) snSc1_22_11 27 [] = true := by decide +kernel
theorem qkSc1_23_10 : edgeQK (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S6) ((sdCs 1).getD 11 qs) snSc1_23_10 27 [] = true := by decide +kernel

end

/-! ## The `Pool`-writing edges, each checked by `edgeW` (`q_leafPool`) -/

public section

theorem pwSc1_21_0 : edgeW (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S0) ((sdCs 1).getD 9 qs) snSc1_21_0 27 [(26, 544, 548), (26, 256, 264)] = true := by decide +kernel
theorem pwSc1_21_2 : edgeW (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S2) ((sdCs 1).getD 9 qs) snSc1_21_2 27 [(8, 128, 344), (26, 552, 560), (26, 544, 548), (26, 256, 264)] = true := by decide +kernel
theorem pwSc1_21_3 : edgeW (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S3) ((sdCs 1).getD 9 qs) snSc1_21_3 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc1_21_4 : edgeW (srcσ wkSc1_21.S4 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 9 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc1_21_6 : edgeW (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S5) ((sdCs 1).getD 9 qs) snSc1_21_6 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc1_21_7 : edgeW (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S3) ((sdCs 1).getD 9 qs) snSc1_21_7 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc1_21_8 : edgeW (srcσ wkSc1_21.S4 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 9 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560), (26, 256, 264)] = true := by decide +kernel
theorem pwSc1_21_10 : edgeW (snapσ ((sdCs 1).getD 9 qs) wkSc1_21.S6) ((sdCs 1).getD 9 qs) snSc1_21_10 27 [(26, 256, 264)] = true := by decide +kernel
theorem pwSc1_21_11 : edgeW (srcσ wkSc1_21.S7 [(275, (.reg .rax)), (268, (.lit (.var 268)))]) ((sdCs 1).getD 9 qs) ((sdCs 1).getD 10 qs) 27 [(26, 256, 264)] = true := by decide +kernel
theorem pwSc1_22_1 : edgeW (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S1) ((sdCs 1).getD 10 qs) snSc1_22_1 27 [(26, 544, 548)] = true := by decide +kernel
theorem pwSc1_22_3 : edgeW (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S3) ((sdCs 1).getD 10 qs) snSc1_22_3 27 [(8, 128, 344), (26, 552, 560), (26, 544, 548)] = true := by decide +kernel
theorem pwSc1_22_4 : edgeW (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S4) ((sdCs 1).getD 10 qs) snSc1_22_4 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_22_5 : edgeW (srcσ wkSc1_22.S5 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 10 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_22_7 : edgeW (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S6) ((sdCs 1).getD 10 qs) snSc1_22_7 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_22_8 : edgeW (snapσ ((sdCs 1).getD 10 qs) wkSc1_22.S4) ((sdCs 1).getD 10 qs) snSc1_22_8 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_22_9 : edgeW (srcσ wkSc1_22.S5 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 10 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_23_1 : edgeW (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S1) ((sdCs 1).getD 11 qs) snSc1_23_1 27 [(8, 128, 344), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_23_2 : edgeW (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S2) ((sdCs 1).getD 11 qs) snSc1_23_2 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_23_3 : edgeW (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S3) ((sdCs 1).getD 11 qs) snSc1_23_3 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_23_4 : edgeW (srcσ wkSc1_23.S4 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 11 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_23_6 : edgeW (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S5) ((sdCs 1).getD 11 qs) snSc1_23_6 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_23_7 : edgeW (snapσ ((sdCs 1).getD 11 qs) wkSc1_23.S3) ((sdCs 1).getD 11 qs) snSc1_23_7 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_23_8 : edgeW (srcσ wkSc1_23.S4 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 11 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_0 : edgeW (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S0) ((sdCs 1).getD 12 qs) snSc1_24_0 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_1 : edgeW (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S1) ((sdCs 1).getD 12 qs) snSc1_24_1 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_2 : edgeW (srcσ wkSc1_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 12 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_4 : edgeW (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S3) ((sdCs 1).getD 12 qs) snSc1_24_4 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_5 : edgeW (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S1) ((sdCs 1).getD 12 qs) snSc1_24_5 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_6 : edgeW (srcσ wkSc1_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 12 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_8 : edgeW (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S4) ((sdCs 1).getD 12 qs) snSc1_24_8 27 [(8, 128, 344), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_9 : edgeW (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S0) ((sdCs 1).getD 12 qs) snSc1_24_9 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_10 : edgeW (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S1) ((sdCs 1).getD 12 qs) snSc1_24_10 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_11 : edgeW (srcσ wkSc1_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 12 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_13 : edgeW (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S3) ((sdCs 1).getD 12 qs) snSc1_24_13 27 [(8, 128, 136), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_14 : edgeW (snapσ ((sdCs 1).getD 12 qs) wkSc1_24.S1) ((sdCs 1).getD 12 qs) snSc1_24_14 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel
theorem pwSc1_24_15 : edgeW (srcσ wkSc1_24.S2 [(268, (.lit (.var 268)))]) ((sdCs 1).getD 12 qs) ((sdCs 1).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548), (26, 552, 560)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
