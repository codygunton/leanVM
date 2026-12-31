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

Part 6 of 8 of `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrGq20 := run code jt cuts rGq20.i rGq20.S
sym_walk wrGq21 := run code jt cuts rGq21.i rGq21.S
sym_walk wrGq22 := run code jt cuts rGq22.i rGq22.S
sym_walk wrGq23 := run code jt cuts rGq23.i rGq23.S
theorem hq_G20 : QChk rGq20 [] 20 .G := .nil wrGq20 (by decide +kernel)
theorem hq_G21 : QChk rGq21 [] 21 .G := .nil wrGq21 (by decide +kernel)
theorem hq_G22 : QChk rGq22 [] 22 .G := .nil wrGq22 (by decide +kernel)
theorem hq_G23 : QChk rGq23 [] 23 .G := .nil wrGq23 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
