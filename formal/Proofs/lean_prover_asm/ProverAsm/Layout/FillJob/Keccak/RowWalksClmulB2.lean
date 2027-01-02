module

public import ProverAsm.Layout.FillJob.Keccak.RowRuns
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts
import ProverAsm.Heavy

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[10]` to `r[19]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 10 to 19.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module. The states'
terms are shared (`sym_walk_shared`): a product's partial products recur in its reduction.

Part 3 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq14 := run code jt cuts rTq14.i (withCl rTq14.S)
sym_walk_shared wrRq14 := run code jt cuts rRq14.i (withCl rRq14.S)
sym_walk_shared wrTq15 := run code jt cuts rTq15.i (withCl rTq15.S)
sym_walk_shared wrRq15 := run code jt cuts rRq15.i (withCl rRq15.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodB2 : Sym := stored wrRq14.S0 1880

theorem prodB2_ok : prodOk prodB2 = true := by decide +kernel

theorem hq_T14 : TqChk rTq14 rRq14 14 := .mk wrTq14 (by decide +kernel)
theorem hq_R14 : QChk rRq14 clWs 14 (.R prodB2) := .cl wrRq14 (by decide +kernel)
theorem hq_T15 : TqChk rTq15 rRq15 15 := .mk wrTq15 (by decide +kernel)
theorem hq_R15 : QChk rRq15 clWs 15 (.R prodB2) := .cl wrRq15 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
