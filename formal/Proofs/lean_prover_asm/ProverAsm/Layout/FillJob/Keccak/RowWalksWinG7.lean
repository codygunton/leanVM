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

Part 8 of 8 of `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksWinG` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrGq27 := run code jt cuts rGq27.i rGq27.S
sym_walk wrGq28 := run code jt cuts rGq28.i rGq28.S
sym_walk wrGq29 := run code jt cuts rGq29.i rGq29.S
theorem hq_G27 : QChk rGq27 [] 27 .G := .nil wrGq27 (by decide +kernel)
theorem hq_G28 : QChk rGq28 [] 28 .G := .nil wrGq28 (by decide +kernel)
theorem hq_G29 : QChk rGq29 [] 29 .G := .nil wrGq29 (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
