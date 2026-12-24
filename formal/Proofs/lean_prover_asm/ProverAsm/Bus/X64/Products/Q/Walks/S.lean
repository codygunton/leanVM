module

public import ProverAsm.Bus.X64.Products.Q.Facts
public import ProverAsm.Bus.X64.Products.Q.EdgeQ
public import ProverAsm.Bus.X64.Products.RL.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.Products.Q.Facts
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `Q`'s walks, `SplitEq::new` and the frees at the end

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkS0 := run code jumpTargets stops rp.i rp.S
sym_walk wkS1 := run code jumpTargets stops se.i se.S
sym_walk wkS2 := run code jumpTargets (stops ++ calls) et1.i et1.S
@[expose] public section

def snS2_0 : Cut2 := snap et1 wkS2.S0 3154

end

sym_walk wkS2_0 := run code jumpTargets stops snS2_0.i snS2_0.S
@[expose] public section

def snS2_1 : Cut2 := snap et1 wkS2.S1 2806

end

sym_walk wkS2_1 := run code jumpTargets stops snS2_1.i snS2_1.S
sym_walk wkS3 := run code jumpTargets stops pa.i pa.S
sym_walk wkS4 := run code jumpTargets stops l8.i l8.S
sym_walk wkS5 := run code jumpTargets stops et2.i et2.S
sym_walk wkS6 := run code jumpTargets stops (fin 5145).i (fin 5145).S
sym_walk wkS7 := run code jumpTargets stops (fin 5151).i (fin 5151).S
sym_walk wkS8 := run code jumpTargets stops (fin 5157).i (fin 5157).S

public section

theorem okS0_1 :
    edgeOk2 (srcσ wkS0.S1 [(689, (.word 2184)), (229, (.lit (.load 22 0 8)))]) rp se 26 wkS0.S1
      [(8, 1192, 2208)] = true := by
  decide +kernel

theorem okS0_2 :
    edgeOk2 (srcσ wkS0.S1 []) rp ch 26 wkS0.S1
      [(8, 1192, 2208)] = true := by
  decide +kernel

theorem okCS1_1 :
    callOk2 (srcσ wkS1.S1 [(262, (.reg .rdx))]) [] [(8, 1472, 248), (8, 1480, 249), (8, 1488, 250)] se et1 27 wkS1.S1
      [(9, 0, 8), (8, 272, 280)] [(8, 1472, 1496), (26, 0, 640)] [] = true := by
  decide +kernel

theorem okS2_0 :
    edgeOk2 (snapσ et1 wkS2.S0) et1 snS2_0 27 wkS2.S0 [(8, 128, 296)] = true := by
  decide +kernel

theorem okCS2_0_0 :
    callOk2 (srcσ wkS2_0.S0 [(252, (.reg .r15))]) [] [(8, 672, 263), (8, 680, 264), (8, 688, 265)] snS2_0 et2 26 wkS2_0.S0
      [(9, 0, 8)] [(8, 672, 696), (26, 0, 640)] [] = true := by
  decide +kernel

theorem okS2_1 :
    edgeOk2 (snapσ et1 wkS2.S1) et1 snS2_1 27 wkS2.S1 [(8, 128, 680)] = true := by
  decide +kernel

theorem okCS2_1_0 :
    callOk2 (srcσ wkS2_1.S0 []) [(.rax, 251)] [(8, 672, 252)] snS2_1 pa 27 wkS2_1.S0
      [(9, 0, 8)] [(8, 672, 680)] [] = true := by
  decide +kernel

theorem okS3_2 :
    edgeOk2 (srcσ wkS3.S2 [(253, (.reg .rax)), (254, (.reg .rcx)), (255, (.lit (.bin .sub .W64 (.bin .add .W64 (.var 249) (.lit 160)) (.lit 160)))), (256, (.lit (.bin .sub .W64 (.bin .add .W64 (.var 252) (.lit 160)) (.lit 160))))]) pa l8 27 wkS3.S2
      [] = true := by
  decide +kernel

theorem okS4_0 :
    edgeOk2 (srcσ wkS4.S0 [(253, (.reg .rax)), (254, (.reg .rcx))]) l8 l8 29 wkS4.S0
      [(28, 0, 192)] = true := by
  decide +kernel

theorem okCS4_1 :
    callOk2 (srcσ wkS4.S1 []) [] [(8, 672, 263), (8, 680, 264), (8, 688, 265)] l8 et2 26 wkS4.S1
      [(9, 0, 8), (28, 0, 192)] [(8, 672, 696), (26, 0, 640)] [] = true := by
  decide +kernel

theorem okS5_0 :
    edgeOk2 (srcσ wkS5.S0 []) et2 (tl 0) 26 wkS5.S0
      [(8, 272, 1368)] = true := by
  decide +kernel

theorem okS6_0 :
    edgeOk2 (srcσ wkS6.S0 []) (fin 5145) (fin 5151) 26 wkS6.S0
      [] = true := by
  decide +kernel

theorem okCS6_1 :
    callOk2 (srcσ wkS6.S1 []) [] [] (fin 5145) (fin 5151) 26 wkS6.S1
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okS7_0 :
    edgeOk2 (srcσ wkS7.S0 []) (fin 5151) (fin 5157) 26 wkS7.S0
      [] = true := by
  decide +kernel

theorem okCS7_1 :
    callOk2 (srcσ wkS7.S1 []) [] [] (fin 5151) (fin 5157) 26 wkS7.S1
      [(9, 0, 8)] [] [] = true := by
  decide +kernel

theorem okS8_0 :
    edgeOk2 (srcσ wkS8.S0 gsS8) (fin 5157) rl 26 wkS8.S0
      [] = true := by
  decide +kernel

end

/-! ## RSP at the panics: the local area's base (`q_leafPanic`) -/

public section

theorem rspS0_S0 : wkS0.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspS1_S0 : wkS1.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspS3_S0 : wkS3.S0.reg .rsp = some (.ptr 8 0) := by decide +kernel
theorem rspS3_S1 : wkS3.S1.reg .rsp = some (.ptr 8 0) := by decide +kernel

end

/-! ## The edges' side conditions on `snap` cuts (`edgeQK`), decided here on the walks' own states (`q_leafEdge`) -/

public section

theorem qkS2_0 : edgeQK (snapσ et1 wkS2.S0) et1 snS2_0 27 [(8, 128, 296)] = true := by decide +kernel
theorem qkS2_1 : edgeQK (snapσ et1 wkS2.S1) et1 snS2_1 27 [(8, 128, 680)] = true := by decide +kernel

/-- The exit edge's side conditions (`edgeQ`, `Q/Exit`'s `q_exit`). -/
theorem okS8_q : edgeQ (srcσ wkS8.S0 gsS8) (fin 5157) rl 26 [] = true := by decide +kernel

/-- The exit edge's ghosts are none of `qK`'s. -/
theorem okS8_k : (srcσ wkS8.S0 gsS8).all (fun q => !qK q.1) = true := by decide +kernel

end

/-! ## `eq_table`'s call sites: `q_eqTableQ`'s side conditions

`SplitEq::new`'s two calls of `eq_table` whose leaf writes only the stack: `se` to `et1` (`wkS1`,
leaf 1, `lo`, `out` at `1472(%rsp)`) and `snS2_0` to `et2` (`wkS2_0`, leaf 0, `hi` with `lo8` empty, `out`
at `672(%rsp)`). The third, from `lo8`'s loop `l8` to `et2` (`wkS4`, leaf 1), writes `lo8`'s last
`F192x8` (region `o0 + 2`, the heap) in its leaf, which `q_eqTableQ` does not cover. -/

public section

/-! ## `se` to `et1` (`wkS1`, leaf 1) -/

theorem eqS1_std : stdB se = true ∧ stdB et1 = true := by decide +kernel
theorem eqS1_born : ∀ r ∈ se.born, r = 8 ∨ r = 9 ∨ 25 ≤ r := by decide +kernel
theorem eqS1_phase : qPhase se.i = 0 ∧ qPhase et1.i = 0 := by decide +kernel
theorem eqS1_task : se.rs[24]? = some (taskG, 1) ∧ et1.rs[24]? = some (taskG, 1) ∧
    et1.dirty.contains (24, 0, 1) = true := by decide +kernel
theorem eqS1_pool : se.rs[26]? = some (229, 640) := by decide +kernel
theorem eqS1_regs : wkS1.S1.reg .rsp = some (.ptr 8 (-8)) ∧ wkS1.S1.reg .rdi = some (.ptr 8 (1472 : Nat)) := by
  decide +kernel
theorem eqS1_keys : KeepsBase (srcσ wkS1.S1 [(262, (.reg .rdx))]) = true ∧
    (exOf [] [(8, 1472, 248), (8, 1480, 249), (8, 1488, 250)]).all keyOk = true := by decide +kernel
theorem eqS1_lim : (∀ q ∈ [((9 : Nat), (0 : Nat), (8 : Nat)), (8, 272, 280)], StackLim q = true) ∧
    (se.dirty.tail ++ ([(9, 0, 8), (8, 272, 280)] ++ [(8, 1472, 1496), (26, 0, 640)])).all
      (fun q => StackLim q || q == (24, 0, 1) || q == (26, 0, 640)) = true := by decide +kernel
theorem eqS1_clim : (∃ q ∈ [((8 : Nat), (1472 : Nat), (1496 : Nat)), (26, 0, 640)],
      q.1 = 8 ∧ q.2.1 ≤ 1472 ∧ 1472 + 24 ≤ q.2.2 ∧ q.2.2 ≤ 3072) ∧
    (26, 0, 640) ∈ [((8 : Nat), (1472 : Nat), (1496 : Nat)), (26, 0, 640)] := by decide +kernel

/-! ## `snS2_0` to `et2` (`wkS2_0`, leaf 0) -/

theorem eqS2_std : stdB snS2_0 = true ∧ stdB et2 = true := by decide +kernel
theorem eqS2_born : ∀ r ∈ snS2_0.born, r = 8 ∨ r = 9 ∨ 25 ≤ r := by decide +kernel
theorem eqS2_phase : qPhase snS2_0.i = 0 ∧ qPhase et2.i = 0 := by decide +kernel
theorem eqS2_task : snS2_0.rs[24]? = some (taskG, 1) ∧ et2.rs[24]? = some (taskG, 1) ∧
    et2.dirty.contains (24, 0, 1) = true := by decide +kernel
theorem eqS2_pool : snS2_0.rs[26]? = some (229, 640) := by decide +kernel
theorem eqS2_regs : wkS2_0.S0.reg .rsp = some (.ptr 8 (-8)) ∧ wkS2_0.S0.reg .rdi = some (.ptr 8 (672 : Nat)) := by
  decide +kernel
theorem eqS2_keys : KeepsBase (srcσ wkS2_0.S0 [(252, (.reg .r15))]) = true ∧
    (exOf [] [(8, 672, 263), (8, 680, 264), (8, 688, 265)]).all keyOk = true := by decide +kernel
theorem eqS2_lim : (∀ q ∈ [((9 : Nat), (0 : Nat), (8 : Nat))], StackLim q = true) ∧
    (snS2_0.dirty.tail ++ ([(9, 0, 8)] ++ [(8, 672, 696), (26, 0, 640)])).all
      (fun q => StackLim q || q == (24, 0, 1) || q == (26, 0, 640)) = true := by decide +kernel
theorem eqS2_clim : (∃ q ∈ [((8 : Nat), (672 : Nat), (696 : Nat)), (26, 0, 640)],
      q.1 = 8 ∧ q.2.1 ≤ 672 ∧ 672 + 24 ≤ q.2.2 ∧ q.2.2 ≤ 3072) ∧
    (26, 0, 640) ∈ [((8 : Nat), (672 : Nat), (696 : Nat)), (26, 0, 640)] := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Q
