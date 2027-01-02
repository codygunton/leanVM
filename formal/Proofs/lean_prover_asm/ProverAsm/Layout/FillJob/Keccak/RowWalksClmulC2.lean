module

public import ProverAsm.Layout.FillJob.Keccak.RowRuns
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts
import ProverAsm.Heavy

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[20]` to `r[29]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 20 to 29.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module. The states'
terms are shared (`sym_walk_shared`): a product's partial products recur in its reduction.

Part 3 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq24 := run code jt cuts rTq24.i (withCl rTq24.S)
sym_walk_shared wrRq24 := run code jt cuts rRq24.i (withCl rRq24.S)
sym_walk_shared wrTq25 := run code jt cuts rTq25.i (withCl rTq25.S)
sym_walk_shared wrRq25 := run code jt cuts rRq25.i (withCl rRq25.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodC2 : Sym := stored wrRq24.S0 1960

theorem prodC2_ok : prodOk prodC2 = true := by decide +kernel

theorem hq_T24 : TqChk rTq24 rRq24 24 := .mk wrTq24 (by decide +kernel)
theorem hq_R24 : QChk rRq24 clWs 24 (.R prodC2) := .cl wrRq24 (by decide +kernel)
theorem hq_T25 : TqChk rTq25 rRq25 25 := .mk wrTq25 (by decide +kernel)
theorem hq_R25 : QChk rRq25 clWs 25 (.R prodC2) := .cl wrRq25 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
