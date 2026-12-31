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

Part 4 of 8 of `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrGq12 := run code jt cuts rGq12.i rGq12.S
sym_walk wrGq13 := run code jt cuts rGq13.i rGq13.S
sym_walk wrGq14 := run code jt cuts rGq14.i rGq14.S
sym_walk wrGq15 := run code jt cuts rGq15.i rGq15.S
theorem hq_G12 : QChk rGq12 [] 12 .G := .nil wrGq12 (by decide +kernel)
theorem hq_G13 : QChk rGq13 [] 13 .G := .nil wrGq13 (by decide +kernel)
theorem hq_G14 : QChk rGq14 [] 14 .G := .nil wrGq14 (by decide +kernel)
theorem hq_G15 : QChk rGq15 [] 15 .G := .nil wrGq15 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
