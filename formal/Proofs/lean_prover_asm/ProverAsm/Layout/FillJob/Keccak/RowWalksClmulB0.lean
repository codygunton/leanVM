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

Part 1 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq10 := run code jt cuts rTq10.i (withCl rTq10.S)
sym_walk_shared wrRq10 := run code jt cuts rRq10.i (withCl rRq10.S)
sym_walk_shared wrTq11 := run code jt cuts rTq11.i (withCl rTq11.S)
sym_walk_shared wrRq11 := run code jt cuts rRq11.i (withCl rRq11.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodB : Sym := stored wrRq10.S0 1848

theorem prodB_ok : prodOk prodB = true := by decide +kernel

theorem hq_T10 : TqChk rTq10 rRq10 10 := .mk wrTq10 (by decide +kernel)
theorem hq_R10 : QChk rRq10 clWs 10 (.R prodB) := .cl wrRq10 (by decide +kernel)
theorem hq_T11 : TqChk rTq11 rRq11 11 := .mk wrTq11 (by decide +kernel)
theorem hq_R11 : QChk rRq11 clWs 11 (.R prodB) := .cl wrRq11 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
