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

Part 2 of 8 of `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrGq4 := run code jt cuts rGq4.i rGq4.S
sym_walk wrGq5 := run code jt cuts rGq5.i rGq5.S
sym_walk wrGq6 := run code jt cuts rGq6.i rGq6.S
sym_walk wrGq7 := run code jt cuts rGq7.i rGq7.S
theorem hq_G4 : QChk rGq4 [] 4 .G := .nil wrGq4 (by decide +kernel)
theorem hq_G5 : QChk rGq5 [] 5 .G := .nil wrGq5 (by decide +kernel)
theorem hq_G6 : QChk rGq6 [] 6 .G := .nil wrGq6 (by decide +kernel)
theorem hq_G7 : QChk rGq7 [] 7 .G := .nil wrGq7 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
