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

Part 3 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq4 := run code jt cuts rTq4.i (withCl rTq4.S)
sym_walk_shared wrRq4 := run code jt cuts rRq4.i (withCl rRq4.S)
sym_walk_shared wrTq5 := run code jt cuts rTq5.i (withCl rTq5.S)
sym_walk_shared wrRq5 := run code jt cuts rRq5.i (withCl rRq5.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodA2 : Sym := stored wrRq4.S0 1800

theorem prodA2_ok : prodOk prodA2 = true := by decide +kernel

theorem hq_T4 : TqChk rTq4 rRq4 4 := .mk wrTq4 (by decide +kernel)
theorem hq_R4 : QChk rRq4 clWs 4 (.R prodA2) := .cl wrRq4 (by decide +kernel)
theorem hq_T5 : TqChk rTq5 rRq5 5 := .mk wrTq5 (by decide +kernel)
theorem hq_R5 : QChk rRq5 clWs 5 (.R prodA2) := .cl wrRq5 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
