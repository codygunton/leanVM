module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the `r[]` `g_at`s' loads of `gpow[i]`

One walk from each cut `rGq i` of `Keccak.RowCuts`. Each ends at cuts, at the call of `OnceLock::initialize`, or at
the panics' calls.

Then each leaf at a cut, an edge (`edgeOk2`), checked here with the walks' states (`edge_A_B_j`, `j` the leaf's
state), under the ghosts `kσ` gives, in the fast form (`edgeOk2_of_edgeOkF`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrGq0 := run code jt cuts rGq0.i rGq0.S
sym_walk wrGq1 := run code jt cuts rGq1.i rGq1.S
sym_walk wrGq2 := run code jt cuts rGq2.i rGq2.S
sym_walk wrGq3 := run code jt cuts rGq3.i rGq3.S
sym_walk wrGq4 := run code jt cuts rGq4.i rGq4.S
sym_walk wrGq5 := run code jt cuts rGq5.i rGq5.S
sym_walk wrGq6 := run code jt cuts rGq6.i rGq6.S
sym_walk wrGq7 := run code jt cuts rGq7.i rGq7.S
sym_walk wrGq8 := run code jt cuts rGq8.i rGq8.S
sym_walk wrGq9 := run code jt cuts rGq9.i rGq9.S
sym_walk wrGq10 := run code jt cuts rGq10.i rGq10.S
sym_walk wrGq11 := run code jt cuts rGq11.i rGq11.S
sym_walk wrGq12 := run code jt cuts rGq12.i rGq12.S
sym_walk wrGq13 := run code jt cuts rGq13.i rGq13.S
sym_walk wrGq14 := run code jt cuts rGq14.i rGq14.S
sym_walk wrGq15 := run code jt cuts rGq15.i rGq15.S
sym_walk wrGq16 := run code jt cuts rGq16.i rGq16.S
sym_walk wrGq17 := run code jt cuts rGq17.i rGq17.S
sym_walk wrGq18 := run code jt cuts rGq18.i rGq18.S
sym_walk wrGq19 := run code jt cuts rGq19.i rGq19.S
sym_walk wrGq20 := run code jt cuts rGq20.i rGq20.S
sym_walk wrGq21 := run code jt cuts rGq21.i rGq21.S
sym_walk wrGq22 := run code jt cuts rGq22.i rGq22.S
sym_walk wrGq23 := run code jt cuts rGq23.i rGq23.S
sym_walk wrGq24 := run code jt cuts rGq24.i rGq24.S
sym_walk wrGq25 := run code jt cuts rGq25.i rGq25.S
sym_walk wrGq26 := run code jt cuts rGq26.i rGq26.S
sym_walk wrGq27 := run code jt cuts rGq27.i rGq27.S
sym_walk wrGq28 := run code jt cuts rGq28.i rGq28.S
sym_walk wrGq29 := run code jt cuts rGq29.i rGq29.S

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_rGq0_rGq1_0 : edgeOk2 (kσ rGq0 rGq1 wrGq0.S0) rGq0 rGq1 (pOf edgeCap rGq0 rGq1) wrGq0.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq0_rGq1_3 : edgeOk2 (kσ rGq0 rGq1 wrGq0.S3) rGq0 rGq1 (pOf edgeCap rGq0 rGq1) wrGq0.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq0_rTq1_6 : edgeOk2 (kσ rGq0 rTq1 wrGq0.S6) rGq0 rTq1 (pOf edgeCap rGq0 rTq1) wrGq0.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq1_rGq2_0 : edgeOk2 (kσ rGq1 rGq2 wrGq1.S0) rGq1 rGq2 (pOf edgeCap rGq1 rGq2) wrGq1.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq1_rGq2_3 : edgeOk2 (kσ rGq1 rGq2 wrGq1.S3) rGq1 rGq2 (pOf edgeCap rGq1 rGq2) wrGq1.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq1_rTq2_6 : edgeOk2 (kσ rGq1 rTq2 wrGq1.S6) rGq1 rTq2 (pOf edgeCap rGq1 rTq2) wrGq1.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq2_rGq3_0 : edgeOk2 (kσ rGq2 rGq3 wrGq2.S0) rGq2 rGq3 (pOf edgeCap rGq2 rGq3) wrGq2.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq2_rGq3_3 : edgeOk2 (kσ rGq2 rGq3 wrGq2.S3) rGq2 rGq3 (pOf edgeCap rGq2 rGq3) wrGq2.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq2_rTq3_6 : edgeOk2 (kσ rGq2 rTq3 wrGq2.S6) rGq2 rTq3 (pOf edgeCap rGq2 rTq3) wrGq2.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq3_rGq4_0 : edgeOk2 (kσ rGq3 rGq4 wrGq3.S0) rGq3 rGq4 (pOf edgeCap rGq3 rGq4) wrGq3.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq3_rGq4_3 : edgeOk2 (kσ rGq3 rGq4 wrGq3.S3) rGq3 rGq4 (pOf edgeCap rGq3 rGq4) wrGq3.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq3_rTq4_6 : edgeOk2 (kσ rGq3 rTq4 wrGq3.S6) rGq3 rTq4 (pOf edgeCap rGq3 rTq4) wrGq3.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq4_rGq5_0 : edgeOk2 (kσ rGq4 rGq5 wrGq4.S0) rGq4 rGq5 (pOf edgeCap rGq4 rGq5) wrGq4.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq4_rGq5_3 : edgeOk2 (kσ rGq4 rGq5 wrGq4.S3) rGq4 rGq5 (pOf edgeCap rGq4 rGq5) wrGq4.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq4_rTq5_6 : edgeOk2 (kσ rGq4 rTq5 wrGq4.S6) rGq4 rTq5 (pOf edgeCap rGq4 rTq5) wrGq4.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq5_rGq6_0 : edgeOk2 (kσ rGq5 rGq6 wrGq5.S0) rGq5 rGq6 (pOf edgeCap rGq5 rGq6) wrGq5.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq5_rGq6_3 : edgeOk2 (kσ rGq5 rGq6 wrGq5.S3) rGq5 rGq6 (pOf edgeCap rGq5 rGq6) wrGq5.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq5_rTq6_6 : edgeOk2 (kσ rGq5 rTq6 wrGq5.S6) rGq5 rTq6 (pOf edgeCap rGq5 rTq6) wrGq5.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq6_rGq7_0 : edgeOk2 (kσ rGq6 rGq7 wrGq6.S0) rGq6 rGq7 (pOf edgeCap rGq6 rGq7) wrGq6.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq6_rGq7_3 : edgeOk2 (kσ rGq6 rGq7 wrGq6.S3) rGq6 rGq7 (pOf edgeCap rGq6 rGq7) wrGq6.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq6_rTq7_6 : edgeOk2 (kσ rGq6 rTq7 wrGq6.S6) rGq6 rTq7 (pOf edgeCap rGq6 rTq7) wrGq6.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq7_rGq8_0 : edgeOk2 (kσ rGq7 rGq8 wrGq7.S0) rGq7 rGq8 (pOf edgeCap rGq7 rGq8) wrGq7.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq7_rGq8_3 : edgeOk2 (kσ rGq7 rGq8 wrGq7.S3) rGq7 rGq8 (pOf edgeCap rGq7 rGq8) wrGq7.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq7_rTq8_6 : edgeOk2 (kσ rGq7 rTq8 wrGq7.S6) rGq7 rTq8 (pOf edgeCap rGq7 rTq8) wrGq7.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq8_rGq9_0 : edgeOk2 (kσ rGq8 rGq9 wrGq8.S0) rGq8 rGq9 (pOf edgeCap rGq8 rGq9) wrGq8.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq8_rGq9_3 : edgeOk2 (kσ rGq8 rGq9 wrGq8.S3) rGq8 rGq9 (pOf edgeCap rGq8 rGq9) wrGq8.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq8_rTq9_6 : edgeOk2 (kσ rGq8 rTq9 wrGq8.S6) rGq8 rTq9 (pOf edgeCap rGq8 rTq9) wrGq8.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq9_rGq10_0 : edgeOk2 (kσ rGq9 rGq10 wrGq9.S0) rGq9 rGq10 (pOf edgeCap rGq9 rGq10) wrGq9.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq9_rGq10_3 : edgeOk2 (kσ rGq9 rGq10 wrGq9.S3) rGq9 rGq10 (pOf edgeCap rGq9 rGq10) wrGq9.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq9_rTq10_6 : edgeOk2 (kσ rGq9 rTq10 wrGq9.S6) rGq9 rTq10 (pOf edgeCap rGq9 rTq10) wrGq9.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq10_rGq11_0 : edgeOk2 (kσ rGq10 rGq11 wrGq10.S0) rGq10 rGq11 (pOf edgeCap rGq10 rGq11) wrGq10.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq10_rGq11_3 : edgeOk2 (kσ rGq10 rGq11 wrGq10.S3) rGq10 rGq11 (pOf edgeCap rGq10 rGq11) wrGq10.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq10_rTq11_6 : edgeOk2 (kσ rGq10 rTq11 wrGq10.S6) rGq10 rTq11 (pOf edgeCap rGq10 rTq11) wrGq10.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq11_rGq12_0 : edgeOk2 (kσ rGq11 rGq12 wrGq11.S0) rGq11 rGq12 (pOf edgeCap rGq11 rGq12) wrGq11.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq11_rGq12_3 : edgeOk2 (kσ rGq11 rGq12 wrGq11.S3) rGq11 rGq12 (pOf edgeCap rGq11 rGq12) wrGq11.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq11_rTq12_6 : edgeOk2 (kσ rGq11 rTq12 wrGq11.S6) rGq11 rTq12 (pOf edgeCap rGq11 rTq12) wrGq11.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq12_rGq13_0 : edgeOk2 (kσ rGq12 rGq13 wrGq12.S0) rGq12 rGq13 (pOf edgeCap rGq12 rGq13) wrGq12.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq12_rGq13_3 : edgeOk2 (kσ rGq12 rGq13 wrGq12.S3) rGq12 rGq13 (pOf edgeCap rGq12 rGq13) wrGq12.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq12_rTq13_6 : edgeOk2 (kσ rGq12 rTq13 wrGq12.S6) rGq12 rTq13 (pOf edgeCap rGq12 rTq13) wrGq12.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq13_rGq14_0 : edgeOk2 (kσ rGq13 rGq14 wrGq13.S0) rGq13 rGq14 (pOf edgeCap rGq13 rGq14) wrGq13.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq13_rGq14_3 : edgeOk2 (kσ rGq13 rGq14 wrGq13.S3) rGq13 rGq14 (pOf edgeCap rGq13 rGq14) wrGq13.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq13_rTq14_6 : edgeOk2 (kσ rGq13 rTq14 wrGq13.S6) rGq13 rTq14 (pOf edgeCap rGq13 rTq14) wrGq13.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq14_rGq15_0 : edgeOk2 (kσ rGq14 rGq15 wrGq14.S0) rGq14 rGq15 (pOf edgeCap rGq14 rGq15) wrGq14.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq14_rGq15_3 : edgeOk2 (kσ rGq14 rGq15 wrGq14.S3) rGq14 rGq15 (pOf edgeCap rGq14 rGq15) wrGq14.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq14_rTq15_6 : edgeOk2 (kσ rGq14 rTq15 wrGq14.S6) rGq14 rTq15 (pOf edgeCap rGq14 rTq15) wrGq14.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq15_rGq16_0 : edgeOk2 (kσ rGq15 rGq16 wrGq15.S0) rGq15 rGq16 (pOf edgeCap rGq15 rGq16) wrGq15.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq15_rGq16_3 : edgeOk2 (kσ rGq15 rGq16 wrGq15.S3) rGq15 rGq16 (pOf edgeCap rGq15 rGq16) wrGq15.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq15_rTq16_6 : edgeOk2 (kσ rGq15 rTq16 wrGq15.S6) rGq15 rTq16 (pOf edgeCap rGq15 rTq16) wrGq15.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq16_rGq17_0 : edgeOk2 (kσ rGq16 rGq17 wrGq16.S0) rGq16 rGq17 (pOf edgeCap rGq16 rGq17) wrGq16.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq16_rGq17_3 : edgeOk2 (kσ rGq16 rGq17 wrGq16.S3) rGq16 rGq17 (pOf edgeCap rGq16 rGq17) wrGq16.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq16_rTq17_6 : edgeOk2 (kσ rGq16 rTq17 wrGq16.S6) rGq16 rTq17 (pOf edgeCap rGq16 rTq17) wrGq16.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq17_rGq18_0 : edgeOk2 (kσ rGq17 rGq18 wrGq17.S0) rGq17 rGq18 (pOf edgeCap rGq17 rGq18) wrGq17.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq17_rGq18_3 : edgeOk2 (kσ rGq17 rGq18 wrGq17.S3) rGq17 rGq18 (pOf edgeCap rGq17 rGq18) wrGq17.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq17_rTq18_6 : edgeOk2 (kσ rGq17 rTq18 wrGq17.S6) rGq17 rTq18 (pOf edgeCap rGq17 rTq18) wrGq17.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq18_rGq19_0 : edgeOk2 (kσ rGq18 rGq19 wrGq18.S0) rGq18 rGq19 (pOf edgeCap rGq18 rGq19) wrGq18.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq18_rGq19_3 : edgeOk2 (kσ rGq18 rGq19 wrGq18.S3) rGq18 rGq19 (pOf edgeCap rGq18 rGq19) wrGq18.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq18_rTq19_6 : edgeOk2 (kσ rGq18 rTq19 wrGq18.S6) rGq18 rTq19 (pOf edgeCap rGq18 rTq19) wrGq18.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq19_rGq20_0 : edgeOk2 (kσ rGq19 rGq20 wrGq19.S0) rGq19 rGq20 (pOf edgeCap rGq19 rGq20) wrGq19.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq19_rGq20_3 : edgeOk2 (kσ rGq19 rGq20 wrGq19.S3) rGq19 rGq20 (pOf edgeCap rGq19 rGq20) wrGq19.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq19_rTq20_6 : edgeOk2 (kσ rGq19 rTq20 wrGq19.S6) rGq19 rTq20 (pOf edgeCap rGq19 rTq20) wrGq19.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq20_rGq21_0 : edgeOk2 (kσ rGq20 rGq21 wrGq20.S0) rGq20 rGq21 (pOf edgeCap rGq20 rGq21) wrGq20.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq20_rGq21_3 : edgeOk2 (kσ rGq20 rGq21 wrGq20.S3) rGq20 rGq21 (pOf edgeCap rGq20 rGq21) wrGq20.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq20_rTq21_6 : edgeOk2 (kσ rGq20 rTq21 wrGq20.S6) rGq20 rTq21 (pOf edgeCap rGq20 rTq21) wrGq20.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq21_rGq22_0 : edgeOk2 (kσ rGq21 rGq22 wrGq21.S0) rGq21 rGq22 (pOf edgeCap rGq21 rGq22) wrGq21.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq21_rGq22_3 : edgeOk2 (kσ rGq21 rGq22 wrGq21.S3) rGq21 rGq22 (pOf edgeCap rGq21 rGq22) wrGq21.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq21_rTq22_6 : edgeOk2 (kσ rGq21 rTq22 wrGq21.S6) rGq21 rTq22 (pOf edgeCap rGq21 rTq22) wrGq21.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq22_rGq23_0 : edgeOk2 (kσ rGq22 rGq23 wrGq22.S0) rGq22 rGq23 (pOf edgeCap rGq22 rGq23) wrGq22.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq22_rGq23_3 : edgeOk2 (kσ rGq22 rGq23 wrGq22.S3) rGq22 rGq23 (pOf edgeCap rGq22 rGq23) wrGq22.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq22_rTq23_6 : edgeOk2 (kσ rGq22 rTq23 wrGq22.S6) rGq22 rTq23 (pOf edgeCap rGq22 rTq23) wrGq22.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq23_rGq24_0 : edgeOk2 (kσ rGq23 rGq24 wrGq23.S0) rGq23 rGq24 (pOf edgeCap rGq23 rGq24) wrGq23.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq23_rGq24_3 : edgeOk2 (kσ rGq23 rGq24 wrGq23.S3) rGq23 rGq24 (pOf edgeCap rGq23 rGq24) wrGq23.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq23_rTq24_6 : edgeOk2 (kσ rGq23 rTq24 wrGq23.S6) rGq23 rTq24 (pOf edgeCap rGq23 rTq24) wrGq23.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq24_rGq25_0 : edgeOk2 (kσ rGq24 rGq25 wrGq24.S0) rGq24 rGq25 (pOf edgeCap rGq24 rGq25) wrGq24.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq24_rGq25_3 : edgeOk2 (kσ rGq24 rGq25 wrGq24.S3) rGq24 rGq25 (pOf edgeCap rGq24 rGq25) wrGq24.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq24_rTq25_6 : edgeOk2 (kσ rGq24 rTq25 wrGq24.S6) rGq24 rTq25 (pOf edgeCap rGq24 rTq25) wrGq24.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq25_rGq26_0 : edgeOk2 (kσ rGq25 rGq26 wrGq25.S0) rGq25 rGq26 (pOf edgeCap rGq25 rGq26) wrGq25.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq25_rGq26_3 : edgeOk2 (kσ rGq25 rGq26 wrGq25.S3) rGq25 rGq26 (pOf edgeCap rGq25 rGq26) wrGq25.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq25_rTq26_6 : edgeOk2 (kσ rGq25 rTq26 wrGq25.S6) rGq25 rTq26 (pOf edgeCap rGq25 rTq26) wrGq25.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq26_rGq27_0 : edgeOk2 (kσ rGq26 rGq27 wrGq26.S0) rGq26 rGq27 (pOf edgeCap rGq26 rGq27) wrGq26.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq26_rGq27_3 : edgeOk2 (kσ rGq26 rGq27 wrGq26.S3) rGq26 rGq27 (pOf edgeCap rGq26 rGq27) wrGq26.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq26_rTq27_6 : edgeOk2 (kσ rGq26 rTq27 wrGq26.S6) rGq26 rTq27 (pOf edgeCap rGq26 rTq27) wrGq26.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq27_rGq28_0 : edgeOk2 (kσ rGq27 rGq28 wrGq27.S0) rGq27 rGq28 (pOf edgeCap rGq27 rGq28) wrGq27.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq27_rGq28_3 : edgeOk2 (kσ rGq27 rGq28 wrGq27.S3) rGq27 rGq28 (pOf edgeCap rGq27 rGq28) wrGq27.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq27_rTq28_6 : edgeOk2 (kσ rGq27 rTq28 wrGq27.S6) rGq27 rTq28 (pOf edgeCap rGq27 rTq28) wrGq27.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq28_rGq29_0 : edgeOk2 (kσ rGq28 rGq29 wrGq28.S0) rGq28 rGq29 (pOf edgeCap rGq28 rGq29) wrGq28.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq28_rGq29_3 : edgeOk2 (kσ rGq28 rGq29 wrGq28.S3) rGq28 rGq29 (pOf edgeCap rGq28 rGq29) wrGq28.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq28_rTq29_6 : edgeOk2 (kσ rGq28 rTq29 wrGq28.S6) rGq28 rTq29 (pOf edgeCap rGq28 rTq29) wrGq28.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq29_rZ12_2 : edgeOk2 (kσ rGq29 rZ12 wrGq29.S2) rGq29 rZ12 (pOf edgeCap rGq29 rZ12) wrGq29.S2 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq29_rT12_5 : edgeOk2 (kσ rGq29 rT12 wrGq29.S5) rGq29 rT12 (pOf edgeCap rGq29 rT12) wrGq29.S5 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rGq29_rG12_6 : edgeOk2 (kσ rGq29 rG12 wrGq29.S6) rGq29 rG12 (pOf edgeCap rGq29 rG12) wrGq29.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
