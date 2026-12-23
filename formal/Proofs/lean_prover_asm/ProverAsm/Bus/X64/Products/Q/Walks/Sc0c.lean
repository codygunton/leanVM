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
# `gkr::prove_products_with`: `Q`'s walks (part 3 of 3, walks 25 to 32), `round_message_scalar` of tree 0 and its dispatch

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkSc0_25 := run code jumpTargets (stops ++ calls) ((sdCs 0).getD 13 qs).i ((sdCs 0).getD 13 qs).S
@[expose] public section

def snSc0_25_0 : Cut2 := snap ((sdCs 0).getD 13 qs) wkSc0_25.S0 5007

end

sym_walk wkSc0_25_0 := run code jumpTargets stops snSc0_25_0.i snSc0_25_0.S
@[expose] public section

def snSc0_25_1 : Cut2 := snap ((sdCs 0).getD 13 qs) wkSc0_25.S1 5020

end

sym_walk wkSc0_25_1 := run code jumpTargets stops snSc0_25_1.i snSc0_25_1.S
@[expose] public section

def snSc0_25_4 : Cut2 := snap ((sdCs 0).getD 13 qs) wkSc0_25.S3 5060

end

sym_walk wkSc0_25_4 := run code jumpTargets stops snSc0_25_4.i snSc0_25_4.S
@[expose] public section

def snSc0_25_5 : Cut2 := snap ((sdCs 0).getD 13 qs) wkSc0_25.S1 5020

end

sym_walk wkSc0_25_5 := run code jumpTargets stops snSc0_25_5.i snSc0_25_5.S
@[expose] public section

def snSc0_25_8 : Cut2 := snap ((sdCs 0).getD 13 qs) wkSc0_25.S4 5007

end

sym_walk wkSc0_25_8 := run code jumpTargets stops snSc0_25_8.i snSc0_25_8.S
@[expose] public section

def snSc0_25_9 : Cut2 := snap ((sdCs 0).getD 13 qs) wkSc0_25.S5 5020

end

sym_walk wkSc0_25_9 := run code jumpTargets stops snSc0_25_9.i snSc0_25_9.S
@[expose] public section

def snSc0_25_12 : Cut2 := snap ((sdCs 0).getD 13 qs) wkSc0_25.S7 5060

end

sym_walk wkSc0_25_12 := run code jumpTargets stops snSc0_25_12.i snSc0_25_12.S
@[expose] public section

def snSc0_25_13 : Cut2 := snap ((sdCs 0).getD 13 qs) wkSc0_25.S5 5020

end

sym_walk wkSc0_25_13 := run code jumpTargets stops snSc0_25_13.i snSc0_25_13.S
sym_walk wkSc0_26 := run code jumpTargets (stops ++ calls) ((sdCs 0).getD 14 qs).i ((sdCs 0).getD 14 qs).S
@[expose] public section

def snSc0_26_0 : Cut2 := snap ((sdCs 0).getD 14 qs) wkSc0_26.S0 5060

end

sym_walk wkSc0_26_0 := run code jumpTargets stops snSc0_26_0.i snSc0_26_0.S
@[expose] public section

def snSc0_26_1 : Cut2 := snap ((sdCs 0).getD 14 qs) wkSc0_26.S1 5020

end

sym_walk wkSc0_26_1 := run code jumpTargets stops snSc0_26_1.i snSc0_26_1.S
@[expose] public section

def snSc0_26_4 : Cut2 := snap ((sdCs 0).getD 14 qs) wkSc0_26.S1 5020

end

sym_walk wkSc0_26_4 := run code jumpTargets stops snSc0_26_4.i snSc0_26_4.S
sym_walk wkSc0_27 := run code jumpTargets stops ((sdCs 0).getD 15 qs).i ((sdCs 0).getD 15 qs).S
sym_walk wkSc0_28 := run code jumpTargets stops ((sdCs 0).getD 16 qs).i ((sdCs 0).getD 16 qs).S
sym_walk wkSc0_29 := run code jumpTargets stops ((sdCs 0).getD 17 qs).i ((sdCs 0).getD 17 qs).S
sym_walk wkSc0_30 := run code jumpTargets stops ((sdCs 0).getD 18 qs).i ((sdCs 0).getD 18 qs).S
sym_walk wkSc0_31 := run code jumpTargets stops ((sdCs 0).getD 19 qs).i ((sdCs 0).getD 19 qs).S
sym_walk wkSc0_32 := run code jumpTargets (stops ++ calls) ((sdCs 0).getD 20 qs).i ((sdCs 0).getD 20 qs).S
@[expose] public section

def snSc0_32_0 : Cut2 := snap ((sdCs 0).getD 20 qs) wkSc0_32.S0 4937

end

sym_walk wkSc0_32_0 := run code jumpTargets stops snSc0_32_0.i snSc0_32_0.S
@[expose] public section

def snSc0_32_5 : Cut2 := snap ((sdCs 0).getD 20 qs) wkSc0_32.S5 4931

end

sym_walk wkSc0_32_5 := run code jumpTargets stops snSc0_32_5.i snSc0_32_5.S

public section

theorem okSc0_25_0 :
    edgeOk2 (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S0) ((sdCs 0).getD 13 qs) snSc0_25_0 27 wkSc0_25.S0 [(8, 128, 136), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc0_25_0_0 :
    callOk2 (srcσ wkSc0_25_0.S0 []) [] [] snSc0_25_0 ((sdCs 0).getD 14 qs) 27 wkSc0_25_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_25_1 :
    edgeOk2 (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S1) ((sdCs 0).getD 13 qs) snSc0_25_1 27 wkSc0_25.S1 [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc0_25_1_0 :
    callOk2 (srcσ wkSc0_25_1.S0 [(254, (.reg .r15))]) [] [] snSc0_25_1 ((sdCs 0).getD 16 qs) 27 wkSc0_25_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_25_2 :
    edgeOk2 (srcσ wkSc0_25.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 13 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_25.S2
      [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okSc0_25_4 :
    edgeOk2 (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S3) ((sdCs 0).getD 13 qs) snSc0_25_4 27 wkSc0_25.S3 [(8, 128, 136), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc0_25_4_0 :
    callOk2 (srcσ wkSc0_25_4.S0 []) [] [] snSc0_25_4 ((sdCs 0).getD 15 qs) 27 wkSc0_25_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_25_5 :
    edgeOk2 (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S1) ((sdCs 0).getD 13 qs) snSc0_25_5 27 wkSc0_25.S1 [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okCSc0_25_5_0 :
    callOk2 (srcσ wkSc0_25_5.S0 [(254, (.reg .r15))]) [] [] snSc0_25_5 ((sdCs 0).getD 16 qs) 27 wkSc0_25_5.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_25_6 :
    edgeOk2 (srcσ wkSc0_25.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 13 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_25.S2
      [(26, 536, 540), (26, 544, 548)] = true := by
  decide +kernel

theorem okSc0_25_8 :
    edgeOk2 (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S4) ((sdCs 0).getD 13 qs) snSc0_25_8 27 wkSc0_25.S4 [(8, 128, 136), (26, 544, 549)] = true := by
  decide +kernel

theorem okCSc0_25_8_0 :
    callOk2 (srcσ wkSc0_25_8.S0 []) [] [] snSc0_25_8 ((sdCs 0).getD 14 qs) 27 wkSc0_25_8.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_25_9 :
    edgeOk2 (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S5) ((sdCs 0).getD 13 qs) snSc0_25_9 27 wkSc0_25.S5 [(26, 536, 549)] = true := by
  decide +kernel

theorem okCSc0_25_9_0 :
    callOk2 (srcσ wkSc0_25_9.S0 [(254, (.reg .r15))]) [] [] snSc0_25_9 ((sdCs 0).getD 16 qs) 27 wkSc0_25_9.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_25_10 :
    edgeOk2 (srcσ wkSc0_25.S6 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 13 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_25.S6
      [(26, 536, 549)] = true := by
  decide +kernel

theorem okSc0_25_12 :
    edgeOk2 (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S7) ((sdCs 0).getD 13 qs) snSc0_25_12 27 wkSc0_25.S7 [(8, 128, 136), (26, 544, 549)] = true := by
  decide +kernel

theorem okCSc0_25_12_0 :
    callOk2 (srcσ wkSc0_25_12.S0 []) [] [] snSc0_25_12 ((sdCs 0).getD 15 qs) 27 wkSc0_25_12.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_25_13 :
    edgeOk2 (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S5) ((sdCs 0).getD 13 qs) snSc0_25_13 27 wkSc0_25.S5 [(26, 536, 549)] = true := by
  decide +kernel

theorem okCSc0_25_13_0 :
    callOk2 (srcσ wkSc0_25_13.S0 [(254, (.reg .r15))]) [] [] snSc0_25_13 ((sdCs 0).getD 16 qs) 27 wkSc0_25_13.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_25_14 :
    edgeOk2 (srcσ wkSc0_25.S6 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 13 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_25.S6
      [(26, 536, 549)] = true := by
  decide +kernel

theorem okSc0_26_0 :
    edgeOk2 (snapσ ((sdCs 0).getD 14 qs) wkSc0_26.S0) ((sdCs 0).getD 14 qs) snSc0_26_0 27 wkSc0_26.S0 [(8, 128, 136)] = true := by
  decide +kernel

theorem okCSc0_26_0_0 :
    callOk2 (srcσ wkSc0_26_0.S0 []) [] [] snSc0_26_0 ((sdCs 0).getD 15 qs) 27 wkSc0_26_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_26_1 :
    edgeOk2 (snapσ ((sdCs 0).getD 14 qs) wkSc0_26.S1) ((sdCs 0).getD 14 qs) snSc0_26_1 27 wkSc0_26.S1 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc0_26_1_0 :
    callOk2 (srcσ wkSc0_26_1.S0 [(254, (.reg .r15))]) [] [] snSc0_26_1 ((sdCs 0).getD 16 qs) 27 wkSc0_26_1.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_26_2 :
    edgeOk2 (srcσ wkSc0_26.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 14 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_26.S2
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okSc0_26_4 :
    edgeOk2 (snapσ ((sdCs 0).getD 14 qs) wkSc0_26.S1) ((sdCs 0).getD 14 qs) snSc0_26_4 27 wkSc0_26.S1 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc0_26_4_0 :
    callOk2 (srcσ wkSc0_26_4.S0 [(254, (.reg .r15))]) [] [] snSc0_26_4 ((sdCs 0).getD 16 qs) 27 wkSc0_26_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_26_5 :
    edgeOk2 (srcσ wkSc0_26.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 14 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_26.S2
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc0_27_0 :
    callOk2 (srcσ wkSc0_27.S0 [(254, (.reg .r15))]) [] [] ((sdCs 0).getD 15 qs) ((sdCs 0).getD 16 qs) 27 wkSc0_27.S0
      [(9, 0, 8), (26, 536, 540)] [] [] = true := by
  decide +kernel

theorem okSc0_27_1 :
    edgeOk2 (srcσ wkSc0_27.S1 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 15 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_27.S1
      [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc0_27_3 :
    callOk2 (srcσ wkSc0_27.S2 [(254, (.reg .r15))]) [] [] ((sdCs 0).getD 15 qs) ((sdCs 0).getD 16 qs) 27 wkSc0_27.S2
      [(9, 0, 8), (26, 536, 541)] [] [] = true := by
  decide +kernel

theorem okSc0_27_4 :
    edgeOk2 (srcσ wkSc0_27.S3 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 15 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_27.S3
      [(26, 536, 541)] = true := by
  decide +kernel

theorem okSc0_28_0 :
    edgeOk2 (srcσ wkSc0_28.S0 [(268, (.lit (.var 268)))]) ((sdCs 0).getD 16 qs) ((sdCs 0).getD 17 qs) 27 wkSc0_28.S0
      [] = true := by
  decide +kernel

theorem okSc0_29_0 :
    edgeOk2 (srcσ wkSc0_29.S0 [(254, (.word 128)), (268, (.lit (.var 268))), (209, (.word 160))]) ((sdCs 0).getD 17 qs) ((sdCs 0).getD 19 qs) 27 wkSc0_29.S0
      [(8, 128, 1184), (24, 0, 1)] = true := by
  decide +kernel

theorem okCSc0_29_1 :
    callOk2 (srcσ wkSc0_29.S1 [(254, (.reg .rbx)), (209, (.reg .rbx))]) [] [] ((sdCs 0).getD 17 qs) ((sdCs 0).getD 19 qs) 27 wkSc0_29.S1
      [(9, 0, 8), (8, 128, 1184), (24, 0, 1)] [] [] = true := by
  decide +kernel

theorem okSc0_29_2 :
    edgeOk2 (srcσ wkSc0_29.S2 [(239, (.reg .r15)), (240, (.reg .rcx)), (206, (.reg .r11)), (207, (.reg .r10)), (208, (.reg .rdi)), (210, (.reg .r12)), (211, (.reg .r8)), (212, (.reg .rdx)), (214, (.reg .r9)), (215, (.reg .rbx)), (216, (.reg .r14)), (217, (.reg .rsi)), (268, (.lit (.var 268))), (209, (.word 160)), (213, (.word 128)), (241, (.lit (.bin .add .W64 (.var 645) (.lit 0))))]) ((sdCs 0).getD 17 qs) ((sdCs 0).getD 18 qs) 27 wkSc0_29.S2
      [(8, 128, 168), (24, 0, 1)] = true := by
  decide +kernel

theorem okSc0_30_0 :
    edgeOk2 (srcσ wkSc0_30.S0 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 18 qs) ((sdCs 0).getD 19 qs) 27 wkSc0_30.S0
      [(8, 1088, 1184)] = true := by
  decide +kernel

theorem okCSc0_30_1 :
    callOk2 (srcσ wkSc0_30.S1 [(254, (.lit (.var 213)))]) [] [] ((sdCs 0).getD 18 qs) ((sdCs 0).getD 19 qs) 27 wkSc0_30.S1
      [(9, 0, 8), (8, 1088, 1184)] [] [] = true := by
  decide +kernel

theorem okSc0_30_2 :
    edgeOk2 (srcσ wkSc0_30.S2 [(239, (.reg .r15)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 18 qs) ((sdCs 0).getD 18 qs) 28 wkSc0_30.S2
      [] = true := by
  decide +kernel

theorem okSc0_30_3 :
    edgeOk2 (srcσ wkSc0_30.S3 [(254, (.word 128)), (268, (.lit (.var 268))), (209, (.word 160))]) ((sdCs 0).getD 18 qs) ((sdCs 0).getD 19 qs) 27 wkSc0_30.S3
      [(8, 128, 1184)] = true := by
  decide +kernel

theorem okCSc0_30_4 :
    callOk2 (srcσ wkSc0_30.S4 [(254, (.lit (.bin .xor .W64 (.load 27 16 8) (.var 213)))), (209, (.lit (.bin .xor .W64 (.bin .or .W64 (.un .trunc .W32 (.load 27 40 8)) (.bin .shl .W64 (.bin .shr .W64 (.load 27 40 8) (.lit 32)) (.lit 32))) (.var 209))))]) [] [] ((sdCs 0).getD 18 qs) ((sdCs 0).getD 19 qs) 27 wkSc0_30.S4
      [(9, 0, 8), (8, 128, 1184)] [] [] = true := by
  decide +kernel

theorem okSc0_30_5 :
    edgeOk2 (srcσ wkSc0_30.S5 [(239, (.reg .r15)), (206, (.reg .r11)), (207, (.reg .r10)), (208, (.reg .rdi)), (210, (.reg .r12)), (211, (.reg .r8)), (212, (.reg .rdx)), (214, (.reg .r9)), (215, (.reg .rbx)), (216, (.reg .r14)), (217, (.reg .rsi)), (268, (.lit (.var 268))), (209, (.word 160)), (213, (.word 128))]) ((sdCs 0).getD 18 qs) ((sdCs 0).getD 18 qs) 28 wkSc0_30.S5
      [(8, 128, 168)] = true := by
  decide +kernel

theorem okSc0_31_0 :
    edgeOk2 (srcσ wkSc0_31.S0 []) ((sdCs 0).getD 19 qs) (ta 0) 26 wkSc0_31.S0
      [] = true := by
  decide +kernel

theorem okSc0_32_0 :
    edgeOk2 (snapσ ((sdCs 0).getD 20 qs) wkSc0_32.S0) ((sdCs 0).getD 20 qs) snSc0_32_0 27 wkSc0_32.S0 [(26, 536, 540)] = true := by
  decide +kernel

theorem okCSc0_32_0_0 :
    callOk2 (srcσ wkSc0_32_0.S0 []) [] [] snSc0_32_0 ((sdCs 0).getD 4 qs) 27 wkSc0_32_0.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okSc0_32_3 :
    edgeOk2 (srcσ wkSc0_32.S3 [(269, (.reg .r14)), (270, (.reg .rbx)), (271, (.reg .r12)), (268, (.lit (.lit 0))), (272, (.lit (.bin .add .W64 (.bin .add .W64 (.load 26 576 8) (.lit 0)) (.lit 24))))]) ((sdCs 0).getD 20 qs) ((sdCs 0).getD 6 qs) 27 wkSc0_32.S3
      [(26, 0, 540), (8, 40, 1448)] = true := by
  decide +kernel

theorem okSc0_32_4 :
    edgeOk2 (srcσ wkSc0_32.S4 [(268, (.lit (.lit 0)))]) ((sdCs 0).getD 20 qs) ((sdCs 0).getD 5 qs) 27 wkSc0_32.S4
      [(26, 0, 540), (8, 40, 1448)] = true := by
  decide +kernel

theorem okSc0_32_5 :
    edgeOk2 (snapσ ((sdCs 0).getD 20 qs) wkSc0_32.S5) ((sdCs 0).getD 20 qs) snSc0_32_5 27 wkSc0_32.S5 [] = true := by
  decide +kernel

theorem okCSc0_32_5_0 :
    callOk2 (srcσ wkSc0_32_5.S0 []) [] [] snSc0_32_5 ((sdCs 0).getD 3 qs) 27 wkSc0_32_5.S0
      [(9, 0, 8)] [(1000, 0, 0)] [] = true := by
  decide +kernel

end

/-! ## RSP at the panics: the local area's base (`q_leafPanic`) -/

public section

theorem rspSc0_25_S2 : wkSc0_25.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_25_S6 : wkSc0_25.S6.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_26_S2 : wkSc0_26.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_27_S1 : wkSc0_27.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_27_S3 : wkSc0_27.S3.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_28_S0 : wkSc0_28.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_32_S1 : wkSc0_32.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspSc0_32_S2 : wkSc0_32.S2.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkSc0_26_0 : edgeQK (snapσ ((sdCs 0).getD 14 qs) wkSc0_26.S0) ((sdCs 0).getD 14 qs) snSc0_26_0 27 [(8, 128, 136)] = true := by decide +kernel
theorem qkSc0_32_5 : edgeQK (snapσ ((sdCs 0).getD 20 qs) wkSc0_32.S5) ((sdCs 0).getD 20 qs) snSc0_32_5 27 [] = true := by decide +kernel

end

/-! ## The `Pool`-writing edges, each checked by `edgeW` (`q_leafPool`) -/

public section

theorem pwSc0_25_0 : edgeW (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S0) ((sdCs 0).getD 13 qs) snSc0_25_0 27 [(8, 128, 136), (26, 544, 548)] = true := by decide +kernel
theorem pwSc0_25_1 : edgeW (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S1) ((sdCs 0).getD 13 qs) snSc0_25_1 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwSc0_25_2 : edgeW (srcσ wkSc0_25.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 13 qs) ((sdCs 0).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwSc0_25_4 : edgeW (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S3) ((sdCs 0).getD 13 qs) snSc0_25_4 27 [(8, 128, 136), (26, 544, 548)] = true := by decide +kernel
theorem pwSc0_25_5 : edgeW (snapσ ((sdCs 0).getD 13 qs) wkSc0_25.S1) ((sdCs 0).getD 13 qs) snSc0_25_5 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwSc0_25_6 : edgeW (srcσ wkSc0_25.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 13 qs) ((sdCs 0).getD 17 qs) 27 [(26, 536, 540), (26, 544, 548)] = true := by decide +kernel
theorem pwSc0_26_1 : edgeW (snapσ ((sdCs 0).getD 14 qs) wkSc0_26.S1) ((sdCs 0).getD 14 qs) snSc0_26_1 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc0_26_2 : edgeW (srcσ wkSc0_26.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 14 qs) ((sdCs 0).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc0_26_4 : edgeW (snapσ ((sdCs 0).getD 14 qs) wkSc0_26.S1) ((sdCs 0).getD 14 qs) snSc0_26_4 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc0_26_5 : edgeW (srcσ wkSc0_26.S2 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 14 qs) ((sdCs 0).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc0_27_1 : edgeW (srcσ wkSc0_27.S1 [(254, (.word 128)), (268, (.lit (.var 268)))]) ((sdCs 0).getD 15 qs) ((sdCs 0).getD 17 qs) 27 [(26, 536, 540)] = true := by decide +kernel
theorem pwSc0_32_0 : edgeW (snapσ ((sdCs 0).getD 20 qs) wkSc0_32.S0) ((sdCs 0).getD 20 qs) snSc0_32_0 27 [(26, 536, 540)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
