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

Part 5 of 8 of `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrGq16 := run code jt cuts rGq16.i rGq16.S
sym_walk wrGq17 := run code jt cuts rGq17.i rGq17.S
sym_walk wrGq18 := run code jt cuts rGq18.i rGq18.S
sym_walk wrGq19 := run code jt cuts rGq19.i rGq19.S
theorem hq_G16 : QChk rGq16 [] 16 .G := .nil wrGq16 (by decide +kernel)
theorem hq_G17 : QChk rGq17 [] 17 .G := .nil wrGq17 (by decide +kernel)
theorem hq_G18 : QChk rGq18 [] 18 .G := .nil wrGq18 (by decide +kernel)
theorem hq_G19 : QChk rGq19 [] 19 .G := .nil wrGq19 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
