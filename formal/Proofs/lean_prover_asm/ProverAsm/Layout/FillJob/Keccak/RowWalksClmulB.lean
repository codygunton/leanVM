module

public import ProverAsm.Layout.FillJob.Keccak.RowRuns
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[10]` to `r[19]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 10 to 19.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module. The states'
terms are shared (`sym_walk_shared`): a product's partial products recur in its reduction.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq10 := run code jt cuts rTq10.i (withCl rTq10.S)
sym_walk_shared wrRq10 := run code jt cuts rRq10.i (withCl rRq10.S)
sym_walk_shared wrTq11 := run code jt cuts rTq11.i (withCl rTq11.S)
sym_walk_shared wrRq11 := run code jt cuts rRq11.i (withCl rRq11.S)
sym_walk_shared wrTq12 := run code jt cuts rTq12.i (withCl rTq12.S)
sym_walk_shared wrRq12 := run code jt cuts rRq12.i (withCl rRq12.S)
sym_walk_shared wrTq13 := run code jt cuts rTq13.i (withCl rTq13.S)
sym_walk_shared wrRq13 := run code jt cuts rRq13.i (withCl rRq13.S)
sym_walk_shared wrTq14 := run code jt cuts rTq14.i (withCl rTq14.S)
sym_walk_shared wrRq14 := run code jt cuts rRq14.i (withCl rRq14.S)
sym_walk_shared wrTq15 := run code jt cuts rTq15.i (withCl rTq15.S)
sym_walk_shared wrRq15 := run code jt cuts rRq15.i (withCl rRq15.S)
sym_walk_shared wrTq16 := run code jt cuts rTq16.i (withCl rTq16.S)
sym_walk_shared wrRq16 := run code jt cuts rRq16.i (withCl rRq16.S)
sym_walk_shared wrTq17 := run code jt cuts rTq17.i (withCl rTq17.S)
sym_walk_shared wrRq17 := run code jt cuts rRq17.i (withCl rRq17.S)
sym_walk_shared wrTq18 := run code jt cuts rTq18.i (withCl rTq18.S)
sym_walk_shared wrRq18 := run code jt cuts rRq18.i (withCl rRq18.S)
sym_walk_shared wrTq19 := run code jt cuts rTq19.i (withCl rTq19.S)
sym_walk_shared wrRq19 := run code jt cuts rRq19.i (withCl rRq19.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodB : Sym := stored wrRq10.S0 1848

theorem prodB_ok : prodOk prodB = true := by decide +kernel

theorem hq_T10 : TqChk rTq10 rRq10 10 := .mk wrTq10 (by decide +kernel)
theorem hq_R10 : QChk rRq10 clWs 10 (.R prodB) := .cl wrRq10 (by decide +kernel)
theorem hq_T11 : TqChk rTq11 rRq11 11 := .mk wrTq11 (by decide +kernel)
theorem hq_R11 : QChk rRq11 clWs 11 (.R prodB) := .cl wrRq11 (by decide +kernel)
theorem hq_T12 : TqChk rTq12 rRq12 12 := .mk wrTq12 (by decide +kernel)
theorem hq_R12 : QChk rRq12 clWs 12 (.R prodB) := .cl wrRq12 (by decide +kernel)
theorem hq_T13 : TqChk rTq13 rRq13 13 := .mk wrTq13 (by decide +kernel)
theorem hq_R13 : QChk rRq13 clWs 13 (.R prodB) := .cl wrRq13 (by decide +kernel)
theorem hq_T14 : TqChk rTq14 rRq14 14 := .mk wrTq14 (by decide +kernel)
theorem hq_R14 : QChk rRq14 clWs 14 (.R prodB) := .cl wrRq14 (by decide +kernel)
theorem hq_T15 : TqChk rTq15 rRq15 15 := .mk wrTq15 (by decide +kernel)
theorem hq_R15 : QChk rRq15 clWs 15 (.R prodB) := .cl wrRq15 (by decide +kernel)
theorem hq_T16 : TqChk rTq16 rRq16 16 := .mk wrTq16 (by decide +kernel)
theorem hq_R16 : QChk rRq16 clWs 16 (.R prodB) := .cl wrRq16 (by decide +kernel)
theorem hq_T17 : TqChk rTq17 rRq17 17 := .mk wrTq17 (by decide +kernel)
theorem hq_R17 : QChk rRq17 clWs 17 (.R prodB) := .cl wrRq17 (by decide +kernel)
theorem hq_T18 : TqChk rTq18 rRq18 18 := .mk wrTq18 (by decide +kernel)
theorem hq_R18 : QChk rRq18 clWs 18 (.R prodB) := .cl wrRq18 (by decide +kernel)
theorem hq_T19 : TqChk rTq19 rRq19 19 := .mk wrTq19 (by decide +kernel)
theorem hq_R19 : QChk rRq19 clWs 19 (.R prodB) := .cl wrRq19 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
