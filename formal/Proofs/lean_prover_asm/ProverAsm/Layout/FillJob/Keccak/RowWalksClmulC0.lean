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

Part 1 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq20 := run code jt cuts rTq20.i (withCl rTq20.S)
sym_walk_shared wrRq20 := run code jt cuts rRq20.i (withCl rRq20.S)
sym_walk_shared wrTq21 := run code jt cuts rTq21.i (withCl rTq21.S)
sym_walk_shared wrRq21 := run code jt cuts rRq21.i (withCl rRq21.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodC : Sym := stored wrRq20.S0 1928

theorem prodC_ok : prodOk prodC = true := by decide +kernel

theorem hq_T20 : TqChk rTq20 rRq20 20 := .mk wrTq20 (by decide +kernel)
theorem hq_R20 : QChk rRq20 clWs 20 (.R prodC) := .cl wrRq20 (by decide +kernel)
theorem hq_T21 : TqChk rTq21 rRq21 21 := .mk wrTq21 (by decide +kernel)
theorem hq_R21 : QChk rRq21 clWs 21 (.R prodC) := .cl wrRq21 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
