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

Part 5 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq28 := run code jt cuts rTq28.i (withCl rTq28.S)
sym_walk_shared wrRq28 := run code jt cuts rRq28.i (withCl rRq28.S)
sym_walk_shared wrTq29 := run code jt cuts rTq29.i (withCl rTq29.S)
sym_walk_shared wrRq29 := run code jt cuts rRq29.i (withCl rRq29.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodC4 : Sym := stored wrRq28.S0 1992

theorem prodC4_ok : prodOk prodC4 = true := by decide +kernel

theorem hq_T28 : TqChk rTq28 rRq28 28 := .mk wrTq28 (by decide +kernel)
theorem hq_R28 : QChk rRq28 clWs 28 (.R prodC4) := .cl wrRq28 (by decide +kernel)
theorem hq_T29 : TqChk rTq29 rRq29 29 := .mk wrTq29 (by decide +kernel)
theorem hq_R29 : QChk rRq29 clWs 29 (.R prodC4) := .cl wrRq29 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
