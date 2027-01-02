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

Part 5 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq18 := run code jt cuts rTq18.i (withCl rTq18.S)
sym_walk_shared wrRq18 := run code jt cuts rRq18.i (withCl rRq18.S)
sym_walk_shared wrTq19 := run code jt cuts rTq19.i (withCl rTq19.S)
sym_walk_shared wrRq19 := run code jt cuts rRq19.i (withCl rRq19.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodB4 : Sym := stored wrRq18.S0 1912

theorem prodB4_ok : prodOk prodB4 = true := by decide +kernel

theorem hq_T18 : TqChk rTq18 rRq18 18 := .mk wrTq18 (by decide +kernel)
theorem hq_R18 : QChk rRq18 clWs 18 (.R prodB4) := .cl wrRq18 (by decide +kernel)
theorem hq_T19 : TqChk rTq19 rRq19 19 := .mk wrTq19 (by decide +kernel)
theorem hq_R19 : QChk rRq19 clWs 19 (.R prodB4) := .cl wrRq19 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
