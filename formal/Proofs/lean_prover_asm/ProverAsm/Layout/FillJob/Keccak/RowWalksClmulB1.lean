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

Part 2 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq12 := run code jt cuts rTq12.i (withCl rTq12.S)
sym_walk_shared wrRq12 := run code jt cuts rRq12.i (withCl rRq12.S)
sym_walk_shared wrTq13 := run code jt cuts rTq13.i (withCl rTq13.S)
sym_walk_shared wrRq13 := run code jt cuts rRq13.i (withCl rRq13.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodB1 : Sym := stored wrRq12.S0 1864

theorem prodB1_ok : prodOk prodB1 = true := by decide +kernel

theorem hq_T12 : TqChk rTq12 rRq12 12 := .mk wrTq12 (by decide +kernel)
theorem hq_R12 : QChk rRq12 clWs 12 (.R prodB1) := .cl wrRq12 (by decide +kernel)
theorem hq_T13 : TqChk rTq13 rRq13 13 := .mk wrTq13 (by decide +kernel)
theorem hq_R13 : QChk rRq13 clWs 13 (.R prodB1) := .cl wrRq13 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
