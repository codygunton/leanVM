module

public import ProverAsm.Bus.X64.Products.Q.Cuts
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
# `gkr::prove_products_with`: `Q`'s walks, from `qs` through the three `QuaternaryLayerState::new` to the states' copy

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkN0 := run code jumpTargets stops qs.i qs.S
sym_walk wkN1 := run code jumpTargets stops n0.hC.i n0.hC.S
sym_walk wkN2 := run code jumpTargets stops n0.rvC.i n0.rvC.S
sym_walk wkN3 := run code jumpTargets stops n0.fC.i n0.fC.S
sym_walk wkN4 := run code jumpTargets stops n0.l4C.i n0.l4C.S
sym_walk wkN5 := run code jumpTargets stops n0.l1C.i n0.l1C.S
sym_walk wkN6 := run code jumpTargets stops n0.l0C.i n0.l0C.S
sym_walk wkN7 := run code jumpTargets stops n0.jC.i n0.jC.S
sym_walk wkN8 := run code jumpTargets stops n1.hC.i n1.hC.S
sym_walk wkN9 := run code jumpTargets stops n1.rvC.i n1.rvC.S
sym_walk wkN10 := run code jumpTargets stops n1.fC.i n1.fC.S
sym_walk wkN11 := run code jumpTargets stops n1.l4C.i n1.l4C.S
sym_walk wkN12 := run code jumpTargets stops n1.l1C.i n1.l1C.S
sym_walk wkN13 := run code jumpTargets stops n1.l0C.i n1.l0C.S
sym_walk wkN14 := run code jumpTargets stops n1.jC.i n1.jC.S
sym_walk wkN15 := run code jumpTargets stops n2.hC.i n2.hC.S
sym_walk wkN16 := run code jumpTargets stops n2.rvC.i n2.rvC.S
sym_walk wkN17 := run code jumpTargets stops n2.fC.i n2.fC.S
sym_walk wkN18 := run code jumpTargets stops n2.l4C.i n2.l4C.S
sym_walk wkN19 := run code jumpTargets stops n2.l1C.i n2.l1C.S
sym_walk wkN20 := run code jumpTargets stops n2.l0C.i n2.l0C.S
sym_walk wkN21 := run code jumpTargets stops n2.jC.i n2.jC.S
sym_walk wkN22 := run code jumpTargets stops mc.i mc.S

public section

theorem okN0_1 :
    edgeOk2 (srcσ wkN0.S1 [(202, (.reg .rax)), (206, (.reg .r15)), (204, (.word 488)), (205, (.word 496)), (207, (.lit (.bin .add .W64 (.var 121) (.bin .mul .W64 (.bin .add .W64 (.bin .add .W64 (.var 201) (.lit 18446744073709551614)) (.bin .mul .W64 (.bin .add .W64 (.var 201) (.lit 18446744073709551614)) (.lit 2))) (.lit 8)))))]) qs n0.hC 26 wkN0.S1
      [(8, 128, 2592)] = true := by
  decide +kernel

theorem okN1_0 :
    edgeOk2 (srcσ wkN1.S0 [(216, (.reg .rbx)), (209, (.word 1472)), (210, (.word 1480)), (208, (.word 1488))]) n0.hC n0.jC 26 wkN1.S0
      [(26, 0, 24), (8, 1472, 1496)] = true := by
  decide +kernel

theorem okCN1_1 :
    callOk2 (srcσ wkN1.S1 [(208, (.reg .rax)), (215, (.reg .rbx))]) [] [(8, 1472, 209), (8, 1480, 210)] n0.hC n0.rvC 26 wkN1.S1
      [(9, 0, 8), (8, 224, 1496), (26, 0, 24)] [(8, 1472, 1488)] [] = true := by
  decide +kernel

theorem okN1_2 :
    edgeOk2 (srcσ wkN1.S2 [(208, (.reg .rax)), (215, (.reg .rbx)), (209, (.word 1472)), (210, (.word 1480))]) n0.hC n0.fC 26 wkN1.S2
      [(26, 0, 24), (8, 1472, 1496)] = true := by
  decide +kernel

theorem okN2_0 :
    edgeOk2 (srcσ wkN2.S0 []) n0.rvC n0.fC 26 wkN2.S0
      [] = true := by
  decide +kernel

theorem okN3_0 :
    edgeOk2 (srcσ wkN3.S0 [(214, (.reg .rax)), (211, (.lit (.bin .add .W64 (.var 210) (.bin .shl .W64 (.bin .add .W64 (.var 208) (.bin .mul .W64 (.var 208) (.lit 2))) (.lit 3)))))]) n0.fC n0.l0C 26 wkN3.S0
      [] = true := by
  decide +kernel

theorem okN3_1 :
    edgeOk2 (srcσ wkN3.S1 [(213, (.reg .rdx)), (211, (.lit (.bin .add .W64 (.var 210) (.bin .shl .W64 (.bin .add .W64 (.var 208) (.bin .mul .W64 (.var 208) (.lit 2))) (.lit 3)))))]) n0.fC n0.l1C 26 wkN3.S1
      [] = true := by
  decide +kernel

theorem okN3_2 :
    edgeOk2 (srcσ wkN3.S2 [(213, (.reg .rdx)), (212, (.reg .r12)), (211, (.lit (.bin .add .W64 (.var 210) (.bin .shl .W64 (.bin .add .W64 (.var 208) (.bin .mul .W64 (.var 208) (.lit 2))) (.lit 3)))))]) n0.fC n0.l4C 26 wkN3.S2
      [] = true := by
  decide +kernel

theorem okN4_0 :
    edgeOk2 (srcσ wkN4.S0 [(212, (.reg .r12)), (211, (.lit (.ptr 26 96)))]) n0.l4C n0.l4C 26 wkN4.S0
      [(26, 0, 96)] = true := by
  decide +kernel

theorem okN4_1 :
    edgeOk2 (srcσ wkN4.S1 [(214, (.reg .rax)), (211, (.lit (.ptr 26 96)))]) n0.l4C n0.l0C 26 wkN4.S1
      [(26, 0, 96)] = true := by
  decide +kernel

theorem okN4_2 :
    edgeOk2 (srcσ wkN4.S2 [(211, (.lit (.ptr 26 96)))]) n0.l4C n0.l1C 26 wkN4.S2
      [(26, 0, 96)] = true := by
  decide +kernel

theorem okN5_0 :
    edgeOk2 (srcσ wkN5.S0 [(213, (.reg .rdx)), (211, (.lit (.ptr 26 24)))]) n0.l1C n0.l1C 26 wkN5.S0
      [(26, 0, 24)] = true := by
  decide +kernel

theorem okN5_1 :
    edgeOk2 (srcσ wkN5.S1 [(214, (.reg .rax)), (211, (.lit (.ptr 26 24)))]) n0.l1C n0.l0C 26 wkN5.S1
      [(26, 0, 24)] = true := by
  decide +kernel

theorem okN6_0 :
    edgeOk2 (srcσ wkN6.S0 [(216, (.reg .rbx))]) n0.l0C n0.jC 26 wkN6.S0
      [(26, 0, 24)] = true := by
  decide +kernel

theorem okN7_1 :
    edgeOk2 (srcσ wkN7.S1 [(202, (.reg .rax)), (218, (.word 672)), (219, (.word 680)), (220, (.word 688)), (207, (.lit (.bin .add .W64 (.var 124) (.bin .mul .W64 (.var 206) (.lit 8)))))]) n0.jC n1.hC 26 wkN7.S1
      [(8, 672, 2296)] = true := by
  decide +kernel

theorem okN8_0 :
    edgeOk2 (srcσ wkN8.S0 [(216, (.reg .rbx)), (209, (.word 1472)), (210, (.word 1480)), (208, (.word 1488))]) n1.hC n1.jC 26 wkN8.S0
      [(26, 0, 24), (8, 1472, 1496)] = true := by
  decide +kernel

theorem okCN8_1 :
    callOk2 (srcσ wkN8.S1 [(208, (.reg .rsi)), (215, (.reg .rbx))]) [] [(8, 1472, 209), (8, 1480, 210)] n1.hC n1.rvC 26 wkN8.S1
      [(9, 0, 8), (8, 160, 1496), (26, 0, 24)] [(8, 1472, 1488)] [] = true := by
  decide +kernel

theorem okN8_2 :
    edgeOk2 (srcσ wkN8.S2 [(208, (.reg .rax)), (215, (.reg .rbx)), (209, (.word 1472)), (210, (.word 1480))]) n1.hC n1.fC 26 wkN8.S2
      [(26, 0, 24), (8, 1472, 1496)] = true := by
  decide +kernel

theorem okN9_0 :
    edgeOk2 (srcσ wkN9.S0 []) n1.rvC n1.fC 26 wkN9.S0
      [] = true := by
  decide +kernel

theorem okN10_0 :
    edgeOk2 (srcσ wkN10.S0 [(214, (.reg .rax)), (211, (.lit (.bin .add .W64 (.var 210) (.bin .shl .W64 (.bin .add .W64 (.var 208) (.bin .mul .W64 (.var 208) (.lit 2))) (.lit 3)))))]) n1.fC n1.l0C 26 wkN10.S0
      [] = true := by
  decide +kernel

theorem okN10_1 :
    edgeOk2 (srcσ wkN10.S1 [(213, (.reg .rdx)), (211, (.lit (.bin .add .W64 (.var 210) (.bin .shl .W64 (.bin .add .W64 (.var 208) (.bin .mul .W64 (.var 208) (.lit 2))) (.lit 3)))))]) n1.fC n1.l1C 26 wkN10.S1
      [] = true := by
  decide +kernel

theorem okN10_2 :
    edgeOk2 (srcσ wkN10.S2 [(213, (.reg .rdx)), (212, (.reg .r12)), (211, (.lit (.bin .add .W64 (.var 210) (.bin .shl .W64 (.bin .add .W64 (.var 208) (.bin .mul .W64 (.var 208) (.lit 2))) (.lit 3)))))]) n1.fC n1.l4C 26 wkN10.S2
      [] = true := by
  decide +kernel

theorem okN11_0 :
    edgeOk2 (srcσ wkN11.S0 [(212, (.reg .r12)), (211, (.lit (.ptr 26 96)))]) n1.l4C n1.l4C 26 wkN11.S0
      [(26, 0, 96)] = true := by
  decide +kernel

theorem okN11_1 :
    edgeOk2 (srcσ wkN11.S1 [(214, (.reg .rax)), (211, (.lit (.ptr 26 96)))]) n1.l4C n1.l0C 26 wkN11.S1
      [(26, 0, 96)] = true := by
  decide +kernel

theorem okN11_2 :
    edgeOk2 (srcσ wkN11.S2 [(211, (.lit (.ptr 26 96)))]) n1.l4C n1.l1C 26 wkN11.S2
      [(26, 0, 96)] = true := by
  decide +kernel

theorem okN12_0 :
    edgeOk2 (srcσ wkN12.S0 [(213, (.reg .rdx)), (211, (.lit (.ptr 26 24)))]) n1.l1C n1.l1C 26 wkN12.S0
      [(26, 0, 24)] = true := by
  decide +kernel

theorem okN12_1 :
    edgeOk2 (srcσ wkN12.S1 [(214, (.reg .rax)), (211, (.lit (.ptr 26 24)))]) n1.l1C n1.l0C 26 wkN12.S1
      [(26, 0, 24)] = true := by
  decide +kernel

theorem okN13_0 :
    edgeOk2 (srcσ wkN13.S0 [(216, (.reg .rbx))]) n1.l0C n1.jC 26 wkN13.S0
      [(26, 0, 24)] = true := by
  decide +kernel

theorem okN14_1 :
    edgeOk2 (srcσ wkN14.S1 [(202, (.reg .rax)), (221, (.word 776)), (222, (.word 784)), (223, (.word 792)), (207, (.lit (.bin .add .W64 (.var 127) (.bin .mul .W64 (.var 206) (.lit 8)))))]) n1.jC n2.hC 26 wkN14.S1
      [(8, 776, 1496)] = true := by
  decide +kernel

theorem okN15_0 :
    edgeOk2 (srcσ wkN15.S0 [(216, (.reg .r15)), (209, (.word 1472)), (210, (.word 1480)), (208, (.word 1488))]) n2.hC n2.jC 26 wkN15.S0
      [(26, 0, 24), (8, 1472, 1496)] = true := by
  decide +kernel

theorem okCN15_1 :
    callOk2 (srcσ wkN15.S1 [(208, (.reg .rsi)), (215, (.reg .r15))]) [] [(8, 1472, 209), (8, 1480, 210)] n2.hC n2.rvC 26 wkN15.S1
      [(9, 0, 8), (8, 160, 1496), (26, 0, 24)] [(8, 1472, 1488)] [] = true := by
  decide +kernel

theorem okN15_2 :
    edgeOk2 (srcσ wkN15.S2 [(208, (.reg .rax)), (215, (.reg .r15)), (209, (.word 1472)), (210, (.word 1480))]) n2.hC n2.fC 26 wkN15.S2
      [(26, 0, 24), (8, 1472, 1496)] = true := by
  decide +kernel

theorem okN16_0 :
    edgeOk2 (srcσ wkN16.S0 []) n2.rvC n2.fC 26 wkN16.S0
      [] = true := by
  decide +kernel

theorem okN17_0 :
    edgeOk2 (srcσ wkN17.S0 [(214, (.reg .rax)), (211, (.lit (.bin .add .W64 (.var 210) (.bin .shl .W64 (.bin .add .W64 (.var 208) (.bin .mul .W64 (.var 208) (.lit 2))) (.lit 3)))))]) n2.fC n2.l0C 26 wkN17.S0
      [] = true := by
  decide +kernel

theorem okN17_1 :
    edgeOk2 (srcσ wkN17.S1 [(213, (.reg .rdx)), (211, (.lit (.bin .add .W64 (.var 210) (.bin .shl .W64 (.bin .add .W64 (.var 208) (.bin .mul .W64 (.var 208) (.lit 2))) (.lit 3)))))]) n2.fC n2.l1C 26 wkN17.S1
      [] = true := by
  decide +kernel

theorem okN17_2 :
    edgeOk2 (srcσ wkN17.S2 [(213, (.reg .rdx)), (212, (.reg .r12)), (211, (.lit (.bin .add .W64 (.var 210) (.bin .shl .W64 (.bin .add .W64 (.var 208) (.bin .mul .W64 (.var 208) (.lit 2))) (.lit 3)))))]) n2.fC n2.l4C 26 wkN17.S2
      [] = true := by
  decide +kernel

theorem okN18_0 :
    edgeOk2 (srcσ wkN18.S0 [(212, (.reg .r12)), (211, (.lit (.ptr 26 96)))]) n2.l4C n2.l4C 26 wkN18.S0
      [(26, 0, 96)] = true := by
  decide +kernel

theorem okN18_1 :
    edgeOk2 (srcσ wkN18.S1 [(214, (.reg .rax)), (211, (.lit (.ptr 26 96)))]) n2.l4C n2.l0C 26 wkN18.S1
      [(26, 0, 96)] = true := by
  decide +kernel

theorem okN18_2 :
    edgeOk2 (srcσ wkN18.S2 [(211, (.lit (.ptr 26 96)))]) n2.l4C n2.l1C 26 wkN18.S2
      [(26, 0, 96)] = true := by
  decide +kernel

theorem okN19_0 :
    edgeOk2 (srcσ wkN19.S0 [(213, (.reg .rdx)), (211, (.lit (.ptr 26 24)))]) n2.l1C n2.l1C 26 wkN19.S0
      [(26, 0, 24)] = true := by
  decide +kernel

theorem okN19_1 :
    edgeOk2 (srcσ wkN19.S1 [(214, (.reg .rax)), (211, (.lit (.ptr 26 24)))]) n2.l1C n2.l0C 26 wkN19.S1
      [(26, 0, 24)] = true := by
  decide +kernel

theorem okN20_0 :
    edgeOk2 (srcσ wkN20.S0 [(216, (.reg .r15))]) n2.l0C n2.jC 26 wkN20.S0
      [(26, 0, 24)] = true := by
  decide +kernel

theorem okCN21_0 :
    callOk2 (srcσ wkN21.S0 [(224, (.lit (.var 209))), (225, (.lit (.var 210))), (226, (.reg .r15))]) [] [] n2.jC mc0 26 wkN21.S0
      [(9, 0, 8), (8, 880, 1496)] [(8, 1808, 2120)] [] = true := by
  decide +kernel

theorem okN22_0 :
    edgeOk2 (srcσ wkN22.S0 [(233, (.reg .rax)), (234, (.reg .rcx))]) mc c0.a1C 26 wkN22.S0
      [(8, 160, 232)] = true := by
  decide +kernel

end

/-! ## RSP at the panics: the local area's base (`q_leafPanic`) -/

public section

theorem rspN0_S0 : wkN0.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspN7_S0 : wkN7.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspN14_S0 : wkN14.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
