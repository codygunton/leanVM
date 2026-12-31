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

Part 3 of 8 of `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrGq8 := run code jt cuts rGq8.i rGq8.S
sym_walk wrGq9 := run code jt cuts rGq9.i rGq9.S
sym_walk wrGq10 := run code jt cuts rGq10.i rGq10.S
sym_walk wrGq11 := run code jt cuts rGq11.i rGq11.S
theorem hq_G8 : QChk rGq8 [] 8 .G := .nil wrGq8 (by decide +kernel)
theorem hq_G9 : QChk rGq9 [] 9 .G := .nil wrGq9 (by decide +kernel)
theorem hq_G10 : QChk rGq10 [] 10 .G := .nil wrGq10 (by decide +kernel)
theorem hq_G11 : QChk rGq11 [] 11 .G := .nil wrGq11 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
