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

Part 5 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq8 := run code jt cuts rTq8.i (withCl rTq8.S)
sym_walk_shared wrRq8 := run code jt cuts rRq8.i (withCl rRq8.S)
sym_walk_shared wrTq9 := run code jt cuts rTq9.i (withCl rTq9.S)
sym_walk_shared wrRq9 := run code jt cuts rRq9.i (withCl rRq9.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodA4 : Sym := stored wrRq8.S0 1832

theorem prodA4_ok : prodOk prodA4 = true := by decide +kernel

theorem hq_T8 : TqChk rTq8 rRq8 8 := .mk wrTq8 (by decide +kernel)
theorem hq_R8 : QChk rRq8 clWs 8 (.R prodA4) := .cl wrRq8 (by decide +kernel)
theorem hq_T9 : TqChk rTq9 rRq9 9 := .mk wrTq9 (by decide +kernel)
theorem hq_R9 : QChk rRq9 clWs 9 (.R prodA4) := .cl wrRq9 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
