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

Part 2 of 5 of `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk_shared wrTq22 := run code jt cuts rTq22.i (withCl rTq22.S)
sym_walk_shared wrRq22 := run code jt cuts rRq22.i (withCl rRq22.S)
sym_walk_shared wrTq23 := run code jt cuts rTq23.i (withCl rTq23.S)
sym_walk_shared wrRq23 := run code jt cuts rRq23.i (withCl rRq23.S)

/-! ## The counts' walks pass their checks (`Keccak.RowRuns`) -/

/-- The inlined product's value, the same term at each count. -/
noncomputable def prodC1 : Sym := stored wrRq22.S0 1944

theorem prodC1_ok : prodOk prodC1 = true := by decide +kernel

theorem hq_T22 : TqChk rTq22 rRq22 22 := .mk wrTq22 (by decide +kernel)
theorem hq_R22 : QChk rRq22 clWs 22 (.R prodC1) := .cl wrRq22 (by decide +kernel)
theorem hq_T23 : TqChk rTq23 rRq23 23 := .mk wrTq23 (by decide +kernel)
theorem hq_R23 : QChk rRq23 clWs 23 (.R prodC1) := .cl wrRq23 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
