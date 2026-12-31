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

Part 1 of 8 of `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrGq0 := run code jt cuts rGq0.i rGq0.S
sym_walk wrGq1 := run code jt cuts rGq1.i rGq1.S
sym_walk wrGq2 := run code jt cuts rGq2.i rGq2.S
sym_walk wrGq3 := run code jt cuts rGq3.i rGq3.S
theorem hq_G0 : QChk rGq0 [] 0 .G := .nil wrGq0 (by decide +kernel)
theorem hq_G1 : QChk rGq1 [] 1 .G := .nil wrGq1 (by decide +kernel)
theorem hq_G2 : QChk rGq2 [] 2 .G := .nil wrGq2 (by decide +kernel)
theorem hq_G3 : QChk rGq3 [] 3 .G := .nil wrGq3 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
