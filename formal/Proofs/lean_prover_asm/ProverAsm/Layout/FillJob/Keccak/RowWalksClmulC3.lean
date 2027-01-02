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

Part 4 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq26 := run code jt cuts rTq26.i (withCl rTq26.S)
sym_walk_shared wrRq26 := run code jt cuts rRq26.i (withCl rRq26.S)
sym_walk_shared wrTq27 := run code jt cuts rTq27.i (withCl rTq27.S)
sym_walk_shared wrRq27 := run code jt cuts rRq27.i (withCl rRq27.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodC3 : Sym := stored wrRq26.S0 1976

theorem prodC3_ok : prodOk prodC3 = true := by decide +kernel

theorem hq_T26 : TqChk rTq26 rRq26 26 := .mk wrTq26 (by decide +kernel)
theorem hq_R26 : QChk rRq26 clWs 26 (.R prodC3) := .cl wrRq26 (by decide +kernel)
theorem hq_T27 : TqChk rTq27 rRq27 27 := .mk wrTq27 (by decide +kernel)
theorem hq_R27 : QChk rRq27 clWs 27 (.R prodC3) := .cl wrRq27 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
