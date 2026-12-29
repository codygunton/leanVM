module

public import ProverAsm.Layout.FillJob.Keccak.RowRuns
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the `r[]` `g_at`s' loads of `gpow[i]`

One walk from each cut `rGq i` of `Keccak.RowCuts`. Each ends at cuts, at the call of `OnceLock::initialize`, or at
the panics' calls.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module.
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

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

theorem hq_G0 : QChk rGq0 [] 0 .G := .nil wrGq0 (by decide +kernel)
theorem hq_G1 : QChk rGq1 [] 1 .G := .nil wrGq1 (by decide +kernel)
theorem hq_G2 : QChk rGq2 [] 2 .G := .nil wrGq2 (by decide +kernel)
theorem hq_G3 : QChk rGq3 [] 3 .G := .nil wrGq3 (by decide +kernel)
theorem hq_G4 : QChk rGq4 [] 4 .G := .nil wrGq4 (by decide +kernel)
theorem hq_G5 : QChk rGq5 [] 5 .G := .nil wrGq5 (by decide +kernel)
theorem hq_G6 : QChk rGq6 [] 6 .G := .nil wrGq6 (by decide +kernel)
theorem hq_G7 : QChk rGq7 [] 7 .G := .nil wrGq7 (by decide +kernel)
theorem hq_G8 : QChk rGq8 [] 8 .G := .nil wrGq8 (by decide +kernel)
theorem hq_G9 : QChk rGq9 [] 9 .G := .nil wrGq9 (by decide +kernel)
theorem hq_G10 : QChk rGq10 [] 10 .G := .nil wrGq10 (by decide +kernel)
theorem hq_G11 : QChk rGq11 [] 11 .G := .nil wrGq11 (by decide +kernel)
theorem hq_G12 : QChk rGq12 [] 12 .G := .nil wrGq12 (by decide +kernel)
theorem hq_G13 : QChk rGq13 [] 13 .G := .nil wrGq13 (by decide +kernel)
theorem hq_G14 : QChk rGq14 [] 14 .G := .nil wrGq14 (by decide +kernel)
theorem hq_G15 : QChk rGq15 [] 15 .G := .nil wrGq15 (by decide +kernel)
theorem hq_G16 : QChk rGq16 [] 16 .G := .nil wrGq16 (by decide +kernel)
theorem hq_G17 : QChk rGq17 [] 17 .G := .nil wrGq17 (by decide +kernel)
theorem hq_G18 : QChk rGq18 [] 18 .G := .nil wrGq18 (by decide +kernel)
theorem hq_G19 : QChk rGq19 [] 19 .G := .nil wrGq19 (by decide +kernel)
theorem hq_G20 : QChk rGq20 [] 20 .G := .nil wrGq20 (by decide +kernel)
theorem hq_G21 : QChk rGq21 [] 21 .G := .nil wrGq21 (by decide +kernel)
theorem hq_G22 : QChk rGq22 [] 22 .G := .nil wrGq22 (by decide +kernel)
theorem hq_G23 : QChk rGq23 [] 23 .G := .nil wrGq23 (by decide +kernel)
theorem hq_G24 : QChk rGq24 [] 24 .G := .nil wrGq24 (by decide +kernel)
theorem hq_G25 : QChk rGq25 [] 25 .G := .nil wrGq25 (by decide +kernel)
theorem hq_G26 : QChk rGq26 [] 26 .G := .nil wrGq26 (by decide +kernel)
theorem hq_G27 : QChk rGq27 [] 27 .G := .nil wrGq27 (by decide +kernel)
theorem hq_G28 : QChk rGq28 [] 28 .G := .nil wrGq28 (by decide +kernel)
theorem hq_G29 : QChk rGq29 [] 29 .G := .nil wrGq29 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
