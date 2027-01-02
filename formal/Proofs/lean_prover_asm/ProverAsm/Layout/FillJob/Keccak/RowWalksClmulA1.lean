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

Part 2 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq2 := run code jt cuts rTq2.i (withCl rTq2.S)
sym_walk_shared wrRq2 := run code jt cuts rRq2.i (withCl rRq2.S)
sym_walk_shared wrTq3 := run code jt cuts rTq3.i (withCl rTq3.S)
sym_walk_shared wrRq3 := run code jt cuts rRq3.i (withCl rRq3.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodA1 : Sym := stored wrRq2.S0 1784

theorem prodA1_ok : prodOk prodA1 = true := by decide +kernel

theorem hq_T2 : TqChk rTq2 rRq2 2 := .mk wrTq2 (by decide +kernel)
theorem hq_R2 : QChk rRq2 clWs 2 (.R prodA1) := .cl wrRq2 (by decide +kernel)
theorem hq_T3 : TqChk rTq3 rRq3 3 := .mk wrTq3 (by decide +kernel)
theorem hq_R3 : QChk rRq3 clWs 3 (.R prodA1) := .cl wrRq3 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
