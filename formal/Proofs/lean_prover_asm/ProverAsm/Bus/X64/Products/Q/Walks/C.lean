module

public import ProverAsm.Bus.X64.Products.Q.Cuts
public import ProverAsm.Bus.X64.Products.Q.EdgeQ
public import ProverAsm.Bus.X64.Products.RL.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.Products.Q.Cuts
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `Q`'s walks, the three inlined `coarsen`

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkC0 := run code jumpTargets stops c0.a1C.i c0.a1C.S
sym_walk wkC1 := run code jumpTargets stops c0.b1C.i c0.b1C.S
sym_walk wkC2 := run code jumpTargets stops c0.pmC.i c0.pmC.S
sym_walk wkC3 := run code jumpTargets stops c0.bkC.i c0.bkC.S
sym_walk wkC4 := run code jumpTargets stops c0.a2C.i c0.a2C.S
sym_walk wkC5 := run code jumpTargets (stops ++ calls) c0.b2C.i c0.b2C.S
@[expose] public section

def snC5_3 : Cut2 := snap c0.b2C wkC5.S3 2406

end

sym_walk wkC5_3 := run code jumpTargets stops snC5_3.i snC5_3.S
@[expose] public section

def snC5_4 : Cut2 := snap c0.b2C wkC5.S4 2401

end

sym_walk wkC5_4 := run code jumpTargets stops snC5_4.i snC5_4.S
sym_walk wkC6 := run code jumpTargets stops (c0.grow c0.ra).i (c0.grow c0.ra).S
sym_walk wkC7 := run code jumpTargets stops (c0.grow c0.rb).i (c0.grow c0.rb).S
sym_walk wkC8 := run code jumpTargets stops c0.stC.i c0.stC.S
sym_walk wkC9 := run code jumpTargets stops c0.jnC.i c0.jnC.S
sym_walk wkC10 := run code jumpTargets stops c1.a1C.i c1.a1C.S
sym_walk wkC11 := run code jumpTargets stops c1.b1C.i c1.b1C.S
sym_walk wkC12 := run code jumpTargets stops c1.pmC.i c1.pmC.S
sym_walk wkC13 := run code jumpTargets stops c1.bkC.i c1.bkC.S
sym_walk wkC14 := run code jumpTargets stops c1.a2C.i c1.a2C.S
sym_walk wkC15 := run code jumpTargets (stops ++ calls) c1.b2C.i c1.b2C.S
@[expose] public section

def snC15_3 : Cut2 := snap c1.b2C wkC15.S3 2515

end

sym_walk wkC15_3 := run code jumpTargets stops snC15_3.i snC15_3.S
@[expose] public section

def snC15_4 : Cut2 := snap c1.b2C wkC15.S4 2510

end

sym_walk wkC15_4 := run code jumpTargets stops snC15_4.i snC15_4.S
sym_walk wkC16 := run code jumpTargets stops (c1.grow c1.ra).i (c1.grow c1.ra).S
sym_walk wkC17 := run code jumpTargets stops (c1.grow c1.rb).i (c1.grow c1.rb).S
sym_walk wkC18 := run code jumpTargets stops c1.stC.i c1.stC.S
sym_walk wkC19 := run code jumpTargets stops c1.jnC.i c1.jnC.S
sym_walk wkC20 := run code jumpTargets stops c2.a1C.i c2.a1C.S
sym_walk wkC21 := run code jumpTargets stops c2.b1C.i c2.b1C.S
sym_walk wkC22 := run code jumpTargets stops c2.pmC.i c2.pmC.S
sym_walk wkC23 := run code jumpTargets stops c2.bkC.i c2.bkC.S
sym_walk wkC24 := run code jumpTargets stops c2.a2C.i c2.a2C.S
sym_walk wkC25 := run code jumpTargets (stops ++ calls) c2.b2C.i c2.b2C.S
@[expose] public section

def snC25_3 : Cut2 := snap c2.b2C wkC25.S3 2626

end

sym_walk wkC25_3 := run code jumpTargets stops snC25_3.i snC25_3.S
@[expose] public section

def snC25_4 : Cut2 := snap c2.b2C wkC25.S4 2621

end

sym_walk wkC25_4 := run code jumpTargets stops snC25_4.i snC25_4.S
sym_walk wkC26 := run code jumpTargets stops (c2.grow c2.ra).i (c2.grow c2.ra).S
sym_walk wkC27 := run code jumpTargets stops (c2.grow c2.rb).i (c2.grow c2.rb).S
sym_walk wkC28 := run code jumpTargets stops c2.stC.i c2.stC.S
sym_walk wkC29 := run code jumpTargets stops c2.jnC.i c2.jnC.S

public section

theorem okC0_0 :
    edgeOk2 (srcσ wkC0.S0 [(239, (.reg .rax)), (240, (.reg .r8)), (241, (.reg .r9))]) c0.a1C c0.jnC 26 wkC0.S0
      [] = true := by
  decide +kernel

theorem okC0_1 :
    edgeOk2 (srcσ wkC0.S1 [(234, (.lit (.var 234)))]) c0.a1C c0.b1C 26 wkC0.S1
      [] = true := by
  decide +kernel

theorem okC1_0 :
    edgeOk2 (srcσ wkC1.S0 [(233, (.reg .rax)), (234, (.reg .rcx))]) c0.b1C c0.a1C 26 wkC1.S0
      [] = true := by
  decide +kernel

theorem okCC1_1 :
    callOk2 (srcσ wkC1.S1 [(236, (.reg .r14)), (237, (.reg .r12)), (238, (.reg .rcx))]) [(.rax, 235)] [] c0.b1C c0.pmC 26 wkC1.S1
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okC2_1 :
    edgeOk2 (srcσ wkC2.S0 [(235, (.lit (.var 235)))]) c0.pmC c0.bkC 26 wkC2.S0
      [] = true := by
  decide +kernel

theorem okC3_0 :
    edgeOk2 (srcσ wkC3.S0 [(239, (.reg .rax)), (240, (.reg .r8)), (241, (.reg .r9))]) c0.bkC c0.a2C 26 wkC3.S0
      [(26, 0, 16)] = true := by
  decide +kernel

theorem okC4_0 :
    edgeOk2 (srcσ wkC4.S0 []) c0.a2C c0.jnC 26 wkC4.S0
      [] = true := by
  decide +kernel

theorem okC4_1 :
    edgeOk2 (srcσ wkC4.S0 [(238, (.lit (.var 238)))]) c0.a2C c0.b2C 26 wkC4.S0
      [] = true := by
  decide +kernel

theorem okC5_0 :
    edgeOk2 (srcσ wkC5.S0 [(238, (.reg .r15))]) c0.b2C c0.a2C 26 wkC5.S0
      [] = true := by
  decide +kernel

theorem okC5_1 :
    edgeOk2 (srcσ wkC5.S1 [(238, (.reg .r14)), (236, (.reg .rbx)), (237, (.reg .r12)), (242, (.lit (.bin .add .W64 (.var 239) (.bin .shl .W64 (.var 241) (.lit 4)))))]) c0.b2C c0.stC 26 wkC5.S1
      [] = true := by
  decide +kernel

theorem okC5_3 :
    edgeOk2 (snapσ c0.b2C wkC5.S3) c0.b2C snC5_3 27 wkC5.S3 [(8, 40, 104)] = true := by
  decide +kernel

theorem okCC5_3_0 :
    callOk2 (srcσ wkC5_3.S0 [(244, (.reg .r15)), (238, (.reg .r14)), (236, (.reg .rbx)), (237, (.reg .r12))]) [(.rax, 243)] [] snC5_3 (c0.grow c0.rb) 26 wkC5_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okC5_4 :
    edgeOk2 (snapσ c0.b2C wkC5.S4) c0.b2C snC5_4 27 wkC5.S4 [(8, 40, 104)] = true := by
  decide +kernel

theorem okCC5_4_0 :
    callOk2 (srcσ wkC5_4.S0 [(244, (.reg .r15)), (238, (.reg .r14)), (236, (.reg .rbx)), (237, (.reg .r12))]) [(.rax, 243)] [] snC5_4 (c0.grow c0.ra) 26 wkC5_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okC6_0 :
    edgeOk2 (srcσ wkC6.S0 []) (c0.grow c0.ra) (c0.grow c0.rb) 26 wkC6.S0
      [] = true := by
  decide +kernel

theorem okC7_1 :
    edgeOk2 (srcσ wkC7.S1 [(239, (.reg .rax)), (240, (.reg .r8)), (242, (.lit (.bin .add .W64 (.var 243) (.bin .shl .W64 (.var 241) (.lit 4)))))]) (c0.grow c0.rb) c0.stC 26 wkC7.S1
      [] = true := by
  decide +kernel

theorem okC8_0 :
    edgeOk2 (srcσ wkC8.S0 [(241, (.reg .r9))]) c0.stC c0.a2C 26 wkC8.S0
      [(26, 0, 16)] = true := by
  decide +kernel

theorem okC9_0 :
    edgeOk2 (srcσ wkC9.S0 [(233, (.reg .rax)), (234, (.reg .rcx)), (680, (.word 1880)), (681, (.word 1888)), (682, (.word 1896))]) c0.jnC c1.a1C 26 wkC9.S0
      [(8, 1880, 1904)] = true := by
  decide +kernel

theorem okC10_0 :
    edgeOk2 (srcσ wkC10.S0 [(239, (.reg .rax)), (240, (.reg .r8)), (241, (.reg .r9)), (245, (.reg .rcx))]) c1.a1C c1.jnC 26 wkC10.S0
      [] = true := by
  decide +kernel

theorem okC10_1 :
    edgeOk2 (srcσ wkC10.S1 [(234, (.lit (.var 234)))]) c1.a1C c1.b1C 26 wkC10.S1
      [] = true := by
  decide +kernel

theorem okC11_0 :
    edgeOk2 (srcσ wkC11.S0 [(233, (.reg .rax)), (234, (.reg .rcx))]) c1.b1C c1.a1C 26 wkC11.S0
      [] = true := by
  decide +kernel

theorem okCC11_1 :
    callOk2 (srcσ wkC11.S1 [(236, (.reg .r15)), (237, (.reg .r12)), (238, (.reg .rcx))]) [(.rax, 235)] [] c1.b1C c1.pmC 26 wkC11.S1
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okC12_1 :
    edgeOk2 (srcσ wkC12.S0 [(235, (.lit (.var 235)))]) c1.pmC c1.bkC 26 wkC12.S0
      [] = true := by
  decide +kernel

theorem okC13_0 :
    edgeOk2 (srcσ wkC13.S0 [(239, (.reg .rax)), (240, (.reg .r8)), (241, (.reg .r9)), (245, (.reg .rcx))]) c1.bkC c1.a2C 26 wkC13.S0
      [(26, 0, 16)] = true := by
  decide +kernel

theorem okC14_0 :
    edgeOk2 (srcσ wkC14.S0 []) c1.a2C c1.jnC 26 wkC14.S0
      [] = true := by
  decide +kernel

theorem okC14_1 :
    edgeOk2 (srcσ wkC14.S0 [(238, (.lit (.var 238)))]) c1.a2C c1.b2C 26 wkC14.S0
      [] = true := by
  decide +kernel

theorem okC15_0 :
    edgeOk2 (srcσ wkC15.S0 [(238, (.reg .r14))]) c1.b2C c1.a2C 26 wkC15.S0
      [] = true := by
  decide +kernel

theorem okC15_1 :
    edgeOk2 (srcσ wkC15.S1 [(238, (.reg .r15)), (236, (.reg .rbx)), (237, (.reg .r12)), (242, (.lit (.bin .add .W64 (.var 239) (.bin .shl .W64 (.var 241) (.lit 4)))))]) c1.b2C c1.stC 26 wkC15.S1
      [] = true := by
  decide +kernel

theorem okC15_3 :
    edgeOk2 (snapσ c1.b2C wkC15.S3) c1.b2C snC15_3 27 wkC15.S3 [(8, 40, 104)] = true := by
  decide +kernel

theorem okCC15_3_0 :
    callOk2 (srcσ wkC15_3.S0 [(244, (.reg .r14)), (238, (.reg .r15)), (236, (.reg .rbx)), (237, (.reg .r12))]) [(.rax, 243)] [] snC15_3 (c1.grow c1.rb) 26 wkC15_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okC15_4 :
    edgeOk2 (snapσ c1.b2C wkC15.S4) c1.b2C snC15_4 27 wkC15.S4 [(8, 40, 104)] = true := by
  decide +kernel

theorem okCC15_4_0 :
    callOk2 (srcσ wkC15_4.S0 [(244, (.reg .r14)), (238, (.reg .r15)), (236, (.reg .rbx)), (237, (.reg .r12))]) [(.rax, 243)] [] snC15_4 (c1.grow c1.ra) 26 wkC15_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okC16_0 :
    edgeOk2 (srcσ wkC16.S0 []) (c1.grow c1.ra) (c1.grow c1.rb) 26 wkC16.S0
      [] = true := by
  decide +kernel

theorem okC17_1 :
    edgeOk2 (srcσ wkC17.S1 [(239, (.reg .rax)), (240, (.reg .r8)), (245, (.reg .rcx)), (242, (.lit (.bin .add .W64 (.var 243) (.bin .shl .W64 (.var 241) (.lit 4)))))]) (c1.grow c1.rb) c1.stC 26 wkC17.S1
      [] = true := by
  decide +kernel

theorem okC18_0 :
    edgeOk2 (srcσ wkC18.S0 [(241, (.reg .r9))]) c1.stC c1.a2C 26 wkC18.S0
      [(26, 0, 16)] = true := by
  decide +kernel

theorem okC19_0 :
    edgeOk2 (srcσ wkC19.S0 [(233, (.reg .rax)), (234, (.reg .rcx)), (683, (.word 1984)), (684, (.word 1992)), (685, (.word 2000))]) c1.jnC c2.a1C 26 wkC19.S0
      [(8, 1984, 2008)] = true := by
  decide +kernel

theorem okC20_0 :
    edgeOk2 (srcσ wkC20.S0 [(239, (.reg .rax)), (240, (.reg .r8)), (241, (.reg .rdi)), (246, (.reg .rsi))]) c2.a1C c2.jnC 26 wkC20.S0
      [] = true := by
  decide +kernel

theorem okC20_1 :
    edgeOk2 (srcσ wkC20.S1 [(234, (.lit (.var 234)))]) c2.a1C c2.b1C 26 wkC20.S1
      [] = true := by
  decide +kernel

theorem okC21_0 :
    edgeOk2 (srcσ wkC21.S0 [(233, (.reg .rax)), (234, (.reg .rcx))]) c2.b1C c2.a1C 26 wkC21.S0
      [] = true := by
  decide +kernel

theorem okCC21_1 :
    callOk2 (srcσ wkC21.S1 [(236, (.reg .r15)), (237, (.reg .r12)), (238, (.reg .rcx))]) [(.rax, 235)] [] c2.b1C c2.pmC 26 wkC21.S1
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okC22_1 :
    edgeOk2 (srcσ wkC22.S0 [(235, (.lit (.var 235)))]) c2.pmC c2.bkC 26 wkC22.S0
      [] = true := by
  decide +kernel

theorem okC23_0 :
    edgeOk2 (srcσ wkC23.S0 [(239, (.reg .rax)), (240, (.reg .r8)), (241, (.reg .rdi)), (246, (.reg .rsi))]) c2.bkC c2.a2C 26 wkC23.S0
      [(26, 0, 16)] = true := by
  decide +kernel

theorem okC24_0 :
    edgeOk2 (srcσ wkC24.S0 []) c2.a2C c2.jnC 26 wkC24.S0
      [] = true := by
  decide +kernel

theorem okC24_1 :
    edgeOk2 (srcσ wkC24.S0 [(238, (.lit (.var 238)))]) c2.a2C c2.b2C 26 wkC24.S0
      [] = true := by
  decide +kernel

theorem okC25_0 :
    edgeOk2 (srcσ wkC25.S0 [(238, (.reg .r14)), (246, (.reg .rsi))]) c2.b2C c2.a2C 26 wkC25.S0
      [] = true := by
  decide +kernel

theorem okC25_1 :
    edgeOk2 (srcσ wkC25.S1 [(238, (.reg .r15)), (236, (.reg .rbx)), (237, (.reg .r12)), (246, (.reg .rsi)), (242, (.lit (.bin .add .W64 (.var 239) (.bin .shl .W64 (.var 241) (.lit 4)))))]) c2.b2C c2.stC 26 wkC25.S1
      [] = true := by
  decide +kernel

theorem okC25_3 :
    edgeOk2 (snapσ c2.b2C wkC25.S3) c2.b2C snC25_3 27 wkC25.S3 [(8, 40, 104)] = true := by
  decide +kernel

theorem okCC25_3_0 :
    callOk2 (srcσ wkC25_3.S0 [(244, (.reg .r14)), (238, (.reg .r15)), (236, (.reg .rbx)), (237, (.reg .r12))]) [(.rax, 243)] [] snC25_3 (c2.grow c2.rb) 26 wkC25_3.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okC25_4 :
    edgeOk2 (snapσ c2.b2C wkC25.S4) c2.b2C snC25_4 27 wkC25.S4 [(8, 40, 104)] = true := by
  decide +kernel

theorem okCC25_4_0 :
    callOk2 (srcσ wkC25_4.S0 [(244, (.reg .r14)), (238, (.reg .r15)), (236, (.reg .rbx)), (237, (.reg .r12))]) [(.rax, 243)] [] snC25_4 (c2.grow c2.ra) 26 wkC25_4.S0
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okC26_0 :
    edgeOk2 (srcσ wkC26.S0 []) (c2.grow c2.ra) (c2.grow c2.rb) 26 wkC26.S0
      [] = true := by
  decide +kernel

theorem okC27_1 :
    edgeOk2 (srcσ wkC27.S1 [(239, (.reg .rax)), (240, (.reg .r8)), (246, (.reg .rsi)), (242, (.lit (.bin .add .W64 (.var 243) (.bin .shl .W64 (.var 241) (.lit 4)))))]) (c2.grow c2.rb) c2.stC 26 wkC27.S1
      [] = true := by
  decide +kernel

theorem okC28_0 :
    edgeOk2 (srcσ wkC28.S0 [(241, (.reg .rdi)), (246, (.reg .rsi))]) c2.stC c2.a2C 26 wkC28.S0
      [(26, 0, 16)] = true := by
  decide +kernel

theorem okC29_1 :
    edgeOk2 (srcσ wkC29.S1 [(686, (.word 2088)), (687, (.word 2096)), (688, (.word 2104)), (689, (.word 2184)), (247, (.word 2192)), (229, (.lit (.load 22 0 8)))]) c2.jnC se 26 wkC29.S1
      [(8, 1192, 2208)] = true := by
  decide +kernel

theorem okC29_2 :
    edgeOk2 (srcσ wkC29.S1 []) c2.jnC ch 26 wkC29.S1
      [(8, 1192, 2208)] = true := by
  decide +kernel

theorem okCC29_3 :
    callOk2 (srcσ wkC29.S2 [(686, (.reg .r8)), (687, (.lit (.var 239))), (688, (.lit (.var 241)))]) [(.rax, 247)] [] c2.jnC rp 26 wkC29.S2
      [(9, 0, 8), (8, 2088, 2112)] [] [] = true := by
  decide +kernel

end

/-! ## RSP at the panics: the local area's base (`q_leafPanic`) -/

public section

theorem rspC2_S0 : wkC2.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspC7_S0 : wkC7.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspC12_S0 : wkC12.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspC17_S0 : wkC17.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspC22_S0 : wkC22.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspC27_S0 : wkC27.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspC29_S0 : wkC29.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkC5_3 : edgeQK (snapσ c0.b2C wkC5.S3) c0.b2C snC5_3 27 [(8, 40, 104)] = true := by decide +kernel
theorem qkC5_4 : edgeQK (snapσ c0.b2C wkC5.S4) c0.b2C snC5_4 27 [(8, 40, 104)] = true := by decide +kernel
theorem qkC15_3 : edgeQK (snapσ c1.b2C wkC15.S3) c1.b2C snC15_3 27 [(8, 40, 104)] = true := by decide +kernel
theorem qkC15_4 : edgeQK (snapσ c1.b2C wkC15.S4) c1.b2C snC15_4 27 [(8, 40, 104)] = true := by decide +kernel
theorem qkC25_3 : edgeQK (snapσ c2.b2C wkC25.S3) c2.b2C snC25_3 27 [(8, 40, 104)] = true := by decide +kernel
theorem qkC25_4 : edgeQK (snapσ c2.b2C wkC25.S4) c2.b2C snC25_4 27 [(8, 40, 104)] = true := by decide +kernel

end

/-! ## `malloc`'s call sites: `q_mallocQ`'s side conditions

`coarsen`'s block in each tree's first loop (`c*.b1C` to `c*.pmC`) and the round point's
(`c2.jnC` to `rp`), decided on the walks' own states. -/

public section

theorem mlC1_cut : stdB c0.b1C = true ∧ stdB c0.pmC = true ∧ (∀ r ∈ c0.b1C.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) ∧
    qPhase c0.b1C.i = 0 ∧ qPhase c0.pmC.i = 0 ∧ c0.b1C.rs[24]? = some (taskG, 1) ∧ c0.pmC.rs[24]? = some (taskG, 1) ∧
    c0.pmC.dirty.contains (24, 0, 1) = true := by decide +kernel
theorem mlC1_leaf : wkC1.S1.reg .rsp = some (.ptr 8 (-8)) ∧ KeepsBase (srcσ wkC1.S1 [(236, (.reg .r14)), (237, (.reg .r12)), (238, (.reg .rcx))]) = true ∧
    (exOf [(.rax, 235)] []).all keyOk = true ∧ (∀ q ∈ ([(9, 0, 8)] : List (Nat × Nat × Nat)), StackLim q = true) ∧
    (c0.b1C.dirty.tail ++ ([(9, 0, 8)] ++ [])).all (fun q => StackLim q || q == (24, 0, 1)) = true := by
  decide +kernel
theorem mlC11_cut : stdB c1.b1C = true ∧ stdB c1.pmC = true ∧ (∀ r ∈ c1.b1C.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) ∧
    qPhase c1.b1C.i = 0 ∧ qPhase c1.pmC.i = 0 ∧ c1.b1C.rs[24]? = some (taskG, 1) ∧ c1.pmC.rs[24]? = some (taskG, 1) ∧
    c1.pmC.dirty.contains (24, 0, 1) = true := by decide +kernel
theorem mlC11_leaf : wkC11.S1.reg .rsp = some (.ptr 8 (-8)) ∧ KeepsBase (srcσ wkC11.S1 [(236, (.reg .r15)), (237, (.reg .r12)), (238, (.reg .rcx))]) = true ∧
    (exOf [(.rax, 235)] []).all keyOk = true ∧ (∀ q ∈ ([(9, 0, 8)] : List (Nat × Nat × Nat)), StackLim q = true) ∧
    (c1.b1C.dirty.tail ++ ([(9, 0, 8)] ++ [])).all (fun q => StackLim q || q == (24, 0, 1)) = true := by
  decide +kernel
theorem mlC21_cut : stdB c2.b1C = true ∧ stdB c2.pmC = true ∧ (∀ r ∈ c2.b1C.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) ∧
    qPhase c2.b1C.i = 0 ∧ qPhase c2.pmC.i = 0 ∧ c2.b1C.rs[24]? = some (taskG, 1) ∧ c2.pmC.rs[24]? = some (taskG, 1) ∧
    c2.pmC.dirty.contains (24, 0, 1) = true := by decide +kernel
theorem mlC21_leaf : wkC21.S1.reg .rsp = some (.ptr 8 (-8)) ∧ KeepsBase (srcσ wkC21.S1 [(236, (.reg .r15)), (237, (.reg .r12)), (238, (.reg .rcx))]) = true ∧
    (exOf [(.rax, 235)] []).all keyOk = true ∧ (∀ q ∈ ([(9, 0, 8)] : List (Nat × Nat × Nat)), StackLim q = true) ∧
    (c2.b1C.dirty.tail ++ ([(9, 0, 8)] ++ [])).all (fun q => StackLim q || q == (24, 0, 1)) = true := by
  decide +kernel
theorem mlC29_cut : stdB c2.jnC = true ∧ stdB rp = true ∧ (∀ r ∈ c2.jnC.born, r = 8 ∨ r = 9 ∨ 25 ≤ r) ∧
    qPhase c2.jnC.i = 0 ∧ qPhase rp.i = 0 ∧ c2.jnC.rs[24]? = some (taskG, 1) ∧ rp.rs[24]? = some (taskG, 1) ∧
    rp.dirty.contains (24, 0, 1) = true := by decide +kernel
theorem mlC29_leaf : wkC29.S2.reg .rsp = some (.ptr 8 (-8)) ∧ KeepsBase (srcσ wkC29.S2 [(686, (.reg .r8)), (687, (.lit (.var 239))), (688, (.lit (.var 241)))]) = true ∧
    (exOf [(.rax, 247)] []).all keyOk = true ∧ (∀ q ∈ ([(9, 0, 8), (8, 2088, 2112)] : List (Nat × Nat × Nat)), StackLim q = true) ∧
    (c2.jnC.dirty.tail ++ ([(9, 0, 8), (8, 2088, 2112)] ++ [])).all (fun q => StackLim q || q == (24, 0, 1)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
