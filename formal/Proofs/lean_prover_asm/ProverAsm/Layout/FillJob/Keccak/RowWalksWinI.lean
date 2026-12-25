module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the `r[]` `g_at`s' `OnceLock::initialize`'s returns

One walk from each cut `rIq i` of `Keccak.RowCuts`. Each ends at cuts, or at the panics' calls.

Then each leaf at a cut, an edge (`edgeOk2`), checked here with the walks' states (`edge_A_B_j`, `j` the leaf's
state), under the ghosts `kσ` gives, in the fast form (`edgeOk2_of_edgeOkF`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrIq0 := run code jt cuts rIq0.i rIq0.S
sym_walk wrIq1 := run code jt cuts rIq1.i rIq1.S
sym_walk wrIq2 := run code jt cuts rIq2.i rIq2.S
sym_walk wrIq3 := run code jt cuts rIq3.i rIq3.S
sym_walk wrIq4 := run code jt cuts rIq4.i rIq4.S
sym_walk wrIq5 := run code jt cuts rIq5.i rIq5.S
sym_walk wrIq6 := run code jt cuts rIq6.i rIq6.S
sym_walk wrIq7 := run code jt cuts rIq7.i rIq7.S
sym_walk wrIq8 := run code jt cuts rIq8.i rIq8.S
sym_walk wrIq9 := run code jt cuts rIq9.i rIq9.S
sym_walk wrIq10 := run code jt cuts rIq10.i rIq10.S
sym_walk wrIq11 := run code jt cuts rIq11.i rIq11.S
sym_walk wrIq12 := run code jt cuts rIq12.i rIq12.S
sym_walk wrIq13 := run code jt cuts rIq13.i rIq13.S
sym_walk wrIq14 := run code jt cuts rIq14.i rIq14.S
sym_walk wrIq15 := run code jt cuts rIq15.i rIq15.S
sym_walk wrIq16 := run code jt cuts rIq16.i rIq16.S
sym_walk wrIq17 := run code jt cuts rIq17.i rIq17.S
sym_walk wrIq18 := run code jt cuts rIq18.i rIq18.S
sym_walk wrIq19 := run code jt cuts rIq19.i rIq19.S
sym_walk wrIq20 := run code jt cuts rIq20.i rIq20.S
sym_walk wrIq21 := run code jt cuts rIq21.i rIq21.S
sym_walk wrIq22 := run code jt cuts rIq22.i rIq22.S
sym_walk wrIq23 := run code jt cuts rIq23.i rIq23.S
sym_walk wrIq24 := run code jt cuts rIq24.i rIq24.S
sym_walk wrIq25 := run code jt cuts rIq25.i rIq25.S
sym_walk wrIq26 := run code jt cuts rIq26.i rIq26.S
sym_walk wrIq27 := run code jt cuts rIq27.i rIq27.S
sym_walk wrIq28 := run code jt cuts rIq28.i rIq28.S
sym_walk wrIq29 := run code jt cuts rIq29.i rIq29.S

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_rIq0_rGq0_1 : edgeOk2 (kσ rIq0 rGq0 wrIq0.S1) rIq0 rGq0 (pOf edgeCap rIq0 rGq0) wrIq0.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq0_rTq0_4 : edgeOk2 (kσ rIq0 rTq0 wrIq0.S4) rIq0 rTq0 (pOf edgeCap rIq0 rTq0) wrIq0.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq1_rGq1_1 : edgeOk2 (kσ rIq1 rGq1 wrIq1.S1) rIq1 rGq1 (pOf edgeCap rIq1 rGq1) wrIq1.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq1_rTq1_4 : edgeOk2 (kσ rIq1 rTq1 wrIq1.S4) rIq1 rTq1 (pOf edgeCap rIq1 rTq1) wrIq1.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq2_rGq2_1 : edgeOk2 (kσ rIq2 rGq2 wrIq2.S1) rIq2 rGq2 (pOf edgeCap rIq2 rGq2) wrIq2.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq2_rTq2_4 : edgeOk2 (kσ rIq2 rTq2 wrIq2.S4) rIq2 rTq2 (pOf edgeCap rIq2 rTq2) wrIq2.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq3_rGq3_1 : edgeOk2 (kσ rIq3 rGq3 wrIq3.S1) rIq3 rGq3 (pOf edgeCap rIq3 rGq3) wrIq3.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq3_rTq3_4 : edgeOk2 (kσ rIq3 rTq3 wrIq3.S4) rIq3 rTq3 (pOf edgeCap rIq3 rTq3) wrIq3.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq4_rGq4_1 : edgeOk2 (kσ rIq4 rGq4 wrIq4.S1) rIq4 rGq4 (pOf edgeCap rIq4 rGq4) wrIq4.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq4_rTq4_4 : edgeOk2 (kσ rIq4 rTq4 wrIq4.S4) rIq4 rTq4 (pOf edgeCap rIq4 rTq4) wrIq4.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq5_rGq5_1 : edgeOk2 (kσ rIq5 rGq5 wrIq5.S1) rIq5 rGq5 (pOf edgeCap rIq5 rGq5) wrIq5.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq5_rTq5_4 : edgeOk2 (kσ rIq5 rTq5 wrIq5.S4) rIq5 rTq5 (pOf edgeCap rIq5 rTq5) wrIq5.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq6_rGq6_1 : edgeOk2 (kσ rIq6 rGq6 wrIq6.S1) rIq6 rGq6 (pOf edgeCap rIq6 rGq6) wrIq6.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq6_rTq6_4 : edgeOk2 (kσ rIq6 rTq6 wrIq6.S4) rIq6 rTq6 (pOf edgeCap rIq6 rTq6) wrIq6.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq7_rGq7_1 : edgeOk2 (kσ rIq7 rGq7 wrIq7.S1) rIq7 rGq7 (pOf edgeCap rIq7 rGq7) wrIq7.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq7_rTq7_4 : edgeOk2 (kσ rIq7 rTq7 wrIq7.S4) rIq7 rTq7 (pOf edgeCap rIq7 rTq7) wrIq7.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq8_rGq8_1 : edgeOk2 (kσ rIq8 rGq8 wrIq8.S1) rIq8 rGq8 (pOf edgeCap rIq8 rGq8) wrIq8.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq8_rTq8_4 : edgeOk2 (kσ rIq8 rTq8 wrIq8.S4) rIq8 rTq8 (pOf edgeCap rIq8 rTq8) wrIq8.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq9_rGq9_1 : edgeOk2 (kσ rIq9 rGq9 wrIq9.S1) rIq9 rGq9 (pOf edgeCap rIq9 rGq9) wrIq9.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq9_rTq9_4 : edgeOk2 (kσ rIq9 rTq9 wrIq9.S4) rIq9 rTq9 (pOf edgeCap rIq9 rTq9) wrIq9.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq10_rGq10_1 : edgeOk2 (kσ rIq10 rGq10 wrIq10.S1) rIq10 rGq10 (pOf edgeCap rIq10 rGq10) wrIq10.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq10_rTq10_4 : edgeOk2 (kσ rIq10 rTq10 wrIq10.S4) rIq10 rTq10 (pOf edgeCap rIq10 rTq10) wrIq10.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq11_rGq11_1 : edgeOk2 (kσ rIq11 rGq11 wrIq11.S1) rIq11 rGq11 (pOf edgeCap rIq11 rGq11) wrIq11.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq11_rTq11_4 : edgeOk2 (kσ rIq11 rTq11 wrIq11.S4) rIq11 rTq11 (pOf edgeCap rIq11 rTq11) wrIq11.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq12_rGq12_1 : edgeOk2 (kσ rIq12 rGq12 wrIq12.S1) rIq12 rGq12 (pOf edgeCap rIq12 rGq12) wrIq12.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq12_rTq12_4 : edgeOk2 (kσ rIq12 rTq12 wrIq12.S4) rIq12 rTq12 (pOf edgeCap rIq12 rTq12) wrIq12.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq13_rGq13_1 : edgeOk2 (kσ rIq13 rGq13 wrIq13.S1) rIq13 rGq13 (pOf edgeCap rIq13 rGq13) wrIq13.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq13_rTq13_4 : edgeOk2 (kσ rIq13 rTq13 wrIq13.S4) rIq13 rTq13 (pOf edgeCap rIq13 rTq13) wrIq13.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq14_rGq14_1 : edgeOk2 (kσ rIq14 rGq14 wrIq14.S1) rIq14 rGq14 (pOf edgeCap rIq14 rGq14) wrIq14.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq14_rTq14_4 : edgeOk2 (kσ rIq14 rTq14 wrIq14.S4) rIq14 rTq14 (pOf edgeCap rIq14 rTq14) wrIq14.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq15_rGq15_1 : edgeOk2 (kσ rIq15 rGq15 wrIq15.S1) rIq15 rGq15 (pOf edgeCap rIq15 rGq15) wrIq15.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq15_rTq15_4 : edgeOk2 (kσ rIq15 rTq15 wrIq15.S4) rIq15 rTq15 (pOf edgeCap rIq15 rTq15) wrIq15.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq16_rGq16_1 : edgeOk2 (kσ rIq16 rGq16 wrIq16.S1) rIq16 rGq16 (pOf edgeCap rIq16 rGq16) wrIq16.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq16_rTq16_4 : edgeOk2 (kσ rIq16 rTq16 wrIq16.S4) rIq16 rTq16 (pOf edgeCap rIq16 rTq16) wrIq16.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq17_rGq17_1 : edgeOk2 (kσ rIq17 rGq17 wrIq17.S1) rIq17 rGq17 (pOf edgeCap rIq17 rGq17) wrIq17.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq17_rTq17_4 : edgeOk2 (kσ rIq17 rTq17 wrIq17.S4) rIq17 rTq17 (pOf edgeCap rIq17 rTq17) wrIq17.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq18_rGq18_1 : edgeOk2 (kσ rIq18 rGq18 wrIq18.S1) rIq18 rGq18 (pOf edgeCap rIq18 rGq18) wrIq18.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq18_rTq18_4 : edgeOk2 (kσ rIq18 rTq18 wrIq18.S4) rIq18 rTq18 (pOf edgeCap rIq18 rTq18) wrIq18.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq19_rGq19_1 : edgeOk2 (kσ rIq19 rGq19 wrIq19.S1) rIq19 rGq19 (pOf edgeCap rIq19 rGq19) wrIq19.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq19_rTq19_4 : edgeOk2 (kσ rIq19 rTq19 wrIq19.S4) rIq19 rTq19 (pOf edgeCap rIq19 rTq19) wrIq19.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq20_rGq20_1 : edgeOk2 (kσ rIq20 rGq20 wrIq20.S1) rIq20 rGq20 (pOf edgeCap rIq20 rGq20) wrIq20.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq20_rTq20_4 : edgeOk2 (kσ rIq20 rTq20 wrIq20.S4) rIq20 rTq20 (pOf edgeCap rIq20 rTq20) wrIq20.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq21_rGq21_1 : edgeOk2 (kσ rIq21 rGq21 wrIq21.S1) rIq21 rGq21 (pOf edgeCap rIq21 rGq21) wrIq21.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq21_rTq21_4 : edgeOk2 (kσ rIq21 rTq21 wrIq21.S4) rIq21 rTq21 (pOf edgeCap rIq21 rTq21) wrIq21.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq22_rGq22_1 : edgeOk2 (kσ rIq22 rGq22 wrIq22.S1) rIq22 rGq22 (pOf edgeCap rIq22 rGq22) wrIq22.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq22_rTq22_4 : edgeOk2 (kσ rIq22 rTq22 wrIq22.S4) rIq22 rTq22 (pOf edgeCap rIq22 rTq22) wrIq22.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq23_rGq23_1 : edgeOk2 (kσ rIq23 rGq23 wrIq23.S1) rIq23 rGq23 (pOf edgeCap rIq23 rGq23) wrIq23.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq23_rTq23_4 : edgeOk2 (kσ rIq23 rTq23 wrIq23.S4) rIq23 rTq23 (pOf edgeCap rIq23 rTq23) wrIq23.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq24_rGq24_1 : edgeOk2 (kσ rIq24 rGq24 wrIq24.S1) rIq24 rGq24 (pOf edgeCap rIq24 rGq24) wrIq24.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq24_rTq24_4 : edgeOk2 (kσ rIq24 rTq24 wrIq24.S4) rIq24 rTq24 (pOf edgeCap rIq24 rTq24) wrIq24.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq25_rGq25_1 : edgeOk2 (kσ rIq25 rGq25 wrIq25.S1) rIq25 rGq25 (pOf edgeCap rIq25 rGq25) wrIq25.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq25_rTq25_4 : edgeOk2 (kσ rIq25 rTq25 wrIq25.S4) rIq25 rTq25 (pOf edgeCap rIq25 rTq25) wrIq25.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq26_rGq26_1 : edgeOk2 (kσ rIq26 rGq26 wrIq26.S1) rIq26 rGq26 (pOf edgeCap rIq26 rGq26) wrIq26.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq26_rTq26_4 : edgeOk2 (kσ rIq26 rTq26 wrIq26.S4) rIq26 rTq26 (pOf edgeCap rIq26 rTq26) wrIq26.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq27_rGq27_1 : edgeOk2 (kσ rIq27 rGq27 wrIq27.S1) rIq27 rGq27 (pOf edgeCap rIq27 rGq27) wrIq27.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq27_rTq27_4 : edgeOk2 (kσ rIq27 rTq27 wrIq27.S4) rIq27 rTq27 (pOf edgeCap rIq27 rTq27) wrIq27.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq28_rGq28_1 : edgeOk2 (kσ rIq28 rGq28 wrIq28.S1) rIq28 rGq28 (pOf edgeCap rIq28 rGq28) wrIq28.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq28_rTq28_4 : edgeOk2 (kσ rIq28 rTq28 wrIq28.S4) rIq28 rTq28 (pOf edgeCap rIq28 rTq28) wrIq28.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq29_rGq29_1 : edgeOk2 (kσ rIq29 rGq29 wrIq29.S1) rIq29 rGq29 (pOf edgeCap rIq29 rGq29) wrIq29.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rIq29_rTq29_4 : edgeOk2 (kσ rIq29 rTq29 wrIq29.S4) rIq29 rTq29 (pOf edgeCap rIq29 rTq29) wrIq29.S4 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
