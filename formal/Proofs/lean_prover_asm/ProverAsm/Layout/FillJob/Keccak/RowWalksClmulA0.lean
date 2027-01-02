module

public import ProverAsm.Layout.FillJob.Keccak.RowRuns
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts
import ProverAsm.Heavy

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[0]` to `r[9]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 0 to 9.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module. The states'
terms are shared (`sym_walk_shared`): a product's partial products recur in its reduction.

Part 1 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA` imports them.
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

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodA : Sym := stored wrRq0.S0 1768

theorem prodA_ok : prodOk prodA = true := by decide +kernel

theorem hq_T0 : TqChk rTq0 rRq0 0 := .mk wrTq0 (by decide +kernel)
theorem hq_R0 : QChk rRq0 clWs 0 (.R prodA) := .cl wrRq0 (by decide +kernel)
theorem hq_T1 : TqChk rTq1 rRq1 1 := .mk wrTq1 (by decide +kernel)
theorem hq_R1 : QChk rRq1 clWs 1 (.R prodA) := .cl wrRq1 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
