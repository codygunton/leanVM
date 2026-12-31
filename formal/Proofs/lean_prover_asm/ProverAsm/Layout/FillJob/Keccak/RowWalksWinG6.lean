module

public import ProverAsm.Layout.FillJob.Keccak.RowRuns
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the `r[]` `g_at`s' loads of `gpow[i]`

One walk from each cut `rGq i` of `Keccak.RowCuts`. Each ends at cuts, at the call of `OnceLock::initialize`, or at
the panics' calls.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module.

Part 7 of 8 of `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrGq24 := run code jt cuts rGq24.i rGq24.S
sym_walk wrGq25 := run code jt cuts rGq25.i rGq25.S
sym_walk wrGq26 := run code jt cuts rGq26.i rGq26.S
theorem hq_G24 : QChk rGq24 [] 24 .G := .nil wrGq24 (by decide +kernel)
theorem hq_G25 : QChk rGq25 [] 25 .G := .nil wrGq25 (by decide +kernel)
theorem hq_G26 : QChk rGq26 [] 26 .G := .nil wrGq26 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
