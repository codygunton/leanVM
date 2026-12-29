module

public import ProverAsm.Layout.FillJob.Keccak.RowRuns
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[20]` to `r[29]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 20 to 29.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module. The states'
terms are shared (`sym_walk_shared`): a product's partial products recur in its reduction.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq20 := run code jt cuts rTq20.i (withCl rTq20.S)
sym_walk_shared wrRq20 := run code jt cuts rRq20.i (withCl rRq20.S)
sym_walk_shared wrTq21 := run code jt cuts rTq21.i (withCl rTq21.S)
sym_walk_shared wrRq21 := run code jt cuts rRq21.i (withCl rRq21.S)
sym_walk_shared wrTq22 := run code jt cuts rTq22.i (withCl rTq22.S)
sym_walk_shared wrRq22 := run code jt cuts rRq22.i (withCl rRq22.S)
sym_walk_shared wrTq23 := run code jt cuts rTq23.i (withCl rTq23.S)
sym_walk_shared wrRq23 := run code jt cuts rRq23.i (withCl rRq23.S)
sym_walk_shared wrTq24 := run code jt cuts rTq24.i (withCl rTq24.S)
sym_walk_shared wrRq24 := run code jt cuts rRq24.i (withCl rRq24.S)
sym_walk_shared wrTq25 := run code jt cuts rTq25.i (withCl rTq25.S)
sym_walk_shared wrRq25 := run code jt cuts rRq25.i (withCl rRq25.S)
sym_walk_shared wrTq26 := run code jt cuts rTq26.i (withCl rTq26.S)
sym_walk_shared wrRq26 := run code jt cuts rRq26.i (withCl rRq26.S)
sym_walk_shared wrTq27 := run code jt cuts rTq27.i (withCl rTq27.S)
sym_walk_shared wrRq27 := run code jt cuts rRq27.i (withCl rRq27.S)
sym_walk_shared wrTq28 := run code jt cuts rTq28.i (withCl rTq28.S)
sym_walk_shared wrRq28 := run code jt cuts rRq28.i (withCl rRq28.S)
sym_walk_shared wrTq29 := run code jt cuts rTq29.i (withCl rTq29.S)
sym_walk_shared wrRq29 := run code jt cuts rRq29.i (withCl rRq29.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodC : Sym := stored wrRq20.S0 1928

theorem prodC_ok : prodOk prodC = true := by decide +kernel

theorem hq_T20 : TqChk rTq20 rRq20 20 := .mk wrTq20 (by decide +kernel)
theorem hq_R20 : QChk rRq20 clWs 20 (.R prodC) := .cl wrRq20 (by decide +kernel)
theorem hq_T21 : TqChk rTq21 rRq21 21 := .mk wrTq21 (by decide +kernel)
theorem hq_R21 : QChk rRq21 clWs 21 (.R prodC) := .cl wrRq21 (by decide +kernel)
theorem hq_T22 : TqChk rTq22 rRq22 22 := .mk wrTq22 (by decide +kernel)
theorem hq_R22 : QChk rRq22 clWs 22 (.R prodC) := .cl wrRq22 (by decide +kernel)
theorem hq_T23 : TqChk rTq23 rRq23 23 := .mk wrTq23 (by decide +kernel)
theorem hq_R23 : QChk rRq23 clWs 23 (.R prodC) := .cl wrRq23 (by decide +kernel)
theorem hq_T24 : TqChk rTq24 rRq24 24 := .mk wrTq24 (by decide +kernel)
theorem hq_R24 : QChk rRq24 clWs 24 (.R prodC) := .cl wrRq24 (by decide +kernel)
theorem hq_T25 : TqChk rTq25 rRq25 25 := .mk wrTq25 (by decide +kernel)
theorem hq_R25 : QChk rRq25 clWs 25 (.R prodC) := .cl wrRq25 (by decide +kernel)
theorem hq_T26 : TqChk rTq26 rRq26 26 := .mk wrTq26 (by decide +kernel)
theorem hq_R26 : QChk rRq26 clWs 26 (.R prodC) := .cl wrRq26 (by decide +kernel)
theorem hq_T27 : TqChk rTq27 rRq27 27 := .mk wrTq27 (by decide +kernel)
theorem hq_R27 : QChk rRq27 clWs 27 (.R prodC) := .cl wrRq27 (by decide +kernel)
theorem hq_T28 : TqChk rTq28 rRq28 28 := .mk wrTq28 (by decide +kernel)
theorem hq_R28 : QChk rRq28 clWs 28 (.R prodC) := .cl wrRq28 (by decide +kernel)
theorem hq_T29 : TqChk rTq29 rRq29 29 := .mk wrTq29 (by decide +kernel)
theorem hq_R29 : QChk rRq29 clWs 29 (.R prodC) := .cl wrRq29 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
