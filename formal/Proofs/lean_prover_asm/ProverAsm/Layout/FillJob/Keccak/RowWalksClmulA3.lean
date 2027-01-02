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

Part 4 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq6 := run code jt cuts rTq6.i (withCl rTq6.S)
sym_walk_shared wrRq6 := run code jt cuts rRq6.i (withCl rRq6.S)
sym_walk_shared wrTq7 := run code jt cuts rTq7.i (withCl rTq7.S)
sym_walk_shared wrRq7 := run code jt cuts rRq7.i (withCl rRq7.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodA3 : Sym := stored wrRq6.S0 1816

theorem prodA3_ok : prodOk prodA3 = true := by decide +kernel

theorem hq_T6 : TqChk rTq6 rRq6 6 := .mk wrTq6 (by decide +kernel)
theorem hq_R6 : QChk rRq6 clWs 6 (.R prodA3) := .cl wrRq6 (by decide +kernel)
theorem hq_T7 : TqChk rTq7 rRq7 7 := .mk wrTq7 (by decide +kernel)
theorem hq_R7 : QChk rRq7 clWs 7 (.R prodA3) := .cl wrRq7 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
