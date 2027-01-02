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

Part 4 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq16 := run code jt cuts rTq16.i (withCl rTq16.S)
sym_walk_shared wrRq16 := run code jt cuts rRq16.i (withCl rRq16.S)
sym_walk_shared wrTq17 := run code jt cuts rTq17.i (withCl rTq17.S)
sym_walk_shared wrRq17 := run code jt cuts rRq17.i (withCl rRq17.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodB3 : Sym := stored wrRq16.S0 1896

theorem prodB3_ok : prodOk prodB3 = true := by decide +kernel

theorem hq_T16 : TqChk rTq16 rRq16 16 := .mk wrTq16 (by decide +kernel)
theorem hq_R16 : QChk rRq16 clWs 16 (.R prodB3) := .cl wrRq16 (by decide +kernel)
theorem hq_T17 : TqChk rTq17 rRq17 17 := .mk wrTq17 (by decide +kernel)
theorem hq_R17 : QChk rRq17 clWs 17 (.R prodB3) := .cl wrRq17 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
