module

public import ProverAsm.Layout.FillJob.Keccak.RowRuns
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[0]` to `r[9]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 0 to 9.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module. The states'
terms are shared (`sym_walk_shared`): a product's partial products recur in its reduction.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq0 := run code jt cuts rTq0.i (withCl rTq0.S)
sym_walk_shared wrRq0 := run code jt cuts rRq0.i (withCl rRq0.S)
sym_walk_shared wrTq1 := run code jt cuts rTq1.i (withCl rTq1.S)
sym_walk_shared wrRq1 := run code jt cuts rRq1.i (withCl rRq1.S)
sym_walk_shared wrTq2 := run code jt cuts rTq2.i (withCl rTq2.S)
sym_walk_shared wrRq2 := run code jt cuts rRq2.i (withCl rRq2.S)
sym_walk_shared wrTq3 := run code jt cuts rTq3.i (withCl rTq3.S)
sym_walk_shared wrRq3 := run code jt cuts rRq3.i (withCl rRq3.S)
sym_walk_shared wrTq4 := run code jt cuts rTq4.i (withCl rTq4.S)
sym_walk_shared wrRq4 := run code jt cuts rRq4.i (withCl rRq4.S)
sym_walk_shared wrTq5 := run code jt cuts rTq5.i (withCl rTq5.S)
sym_walk_shared wrRq5 := run code jt cuts rRq5.i (withCl rRq5.S)
sym_walk_shared wrTq6 := run code jt cuts rTq6.i (withCl rTq6.S)
sym_walk_shared wrRq6 := run code jt cuts rRq6.i (withCl rRq6.S)
sym_walk_shared wrTq7 := run code jt cuts rTq7.i (withCl rTq7.S)
sym_walk_shared wrRq7 := run code jt cuts rRq7.i (withCl rRq7.S)
sym_walk_shared wrTq8 := run code jt cuts rTq8.i (withCl rTq8.S)
sym_walk_shared wrRq8 := run code jt cuts rRq8.i (withCl rRq8.S)
sym_walk_shared wrTq9 := run code jt cuts rTq9.i (withCl rTq9.S)
sym_walk_shared wrRq9 := run code jt cuts rRq9.i (withCl rRq9.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodA : Sym := stored wrRq0.S0 1768

theorem prodA_ok : prodOk prodA = true := by decide +kernel

theorem hq_T0 : TqChk rTq0 rRq0 0 := .mk wrTq0 (by decide +kernel)
theorem hq_R0 : QChk rRq0 clWs 0 (.R prodA) := .cl wrRq0 (by decide +kernel)
theorem hq_T1 : TqChk rTq1 rRq1 1 := .mk wrTq1 (by decide +kernel)
theorem hq_R1 : QChk rRq1 clWs 1 (.R prodA) := .cl wrRq1 (by decide +kernel)
theorem hq_T2 : TqChk rTq2 rRq2 2 := .mk wrTq2 (by decide +kernel)
theorem hq_R2 : QChk rRq2 clWs 2 (.R prodA) := .cl wrRq2 (by decide +kernel)
theorem hq_T3 : TqChk rTq3 rRq3 3 := .mk wrTq3 (by decide +kernel)
theorem hq_R3 : QChk rRq3 clWs 3 (.R prodA) := .cl wrRq3 (by decide +kernel)
theorem hq_T4 : TqChk rTq4 rRq4 4 := .mk wrTq4 (by decide +kernel)
theorem hq_R4 : QChk rRq4 clWs 4 (.R prodA) := .cl wrRq4 (by decide +kernel)
theorem hq_T5 : TqChk rTq5 rRq5 5 := .mk wrTq5 (by decide +kernel)
theorem hq_R5 : QChk rRq5 clWs 5 (.R prodA) := .cl wrRq5 (by decide +kernel)
theorem hq_T6 : TqChk rTq6 rRq6 6 := .mk wrTq6 (by decide +kernel)
theorem hq_R6 : QChk rRq6 clWs 6 (.R prodA) := .cl wrRq6 (by decide +kernel)
theorem hq_T7 : TqChk rTq7 rRq7 7 := .mk wrTq7 (by decide +kernel)
theorem hq_R7 : QChk rRq7 clWs 7 (.R prodA) := .cl wrRq7 (by decide +kernel)
theorem hq_T8 : TqChk rTq8 rRq8 8 := .mk wrTq8 (by decide +kernel)
theorem hq_R8 : QChk rRq8 clWs 8 (.R prodA) := .cl wrRq8 (by decide +kernel)
theorem hq_T9 : TqChk rTq9 rRq9 9 := .mk wrTq9 (by decide +kernel)
theorem hq_R9 : QChk rRq9 clWs 9 (.R prodA) := .cl wrRq9 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
