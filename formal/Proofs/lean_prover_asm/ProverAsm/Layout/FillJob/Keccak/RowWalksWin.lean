module

public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG
public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import ProverAsm.Layout.FillJob.Keccak.RowCount
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the windows, the `memcpy`s' returns

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls. The `r[]` `g_at`s' walks are
`RowWalksWinG`'s (the loads of `gpow[i]`).

Then each walk passes its check of `Keccak.RowSeg` and `Keccak.RowCount`.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrWin := run code jt cuts rWin.i rWin.S
sym_walk wrWi := run code jt cuts rWi.i (withWin rWi.S)
sym_walk wrWo := run code jt cuts rWo.i (withWin rWo.S)
sym_walk wrC2 := run code jt cuts rC2.i rC2.S

/-! ## The walks pass their checks, here because the kernel reads their states only in this module -/

theorem sg_Win : SegChk rWin rWi [] winT0 winT (Ph.N.res (.gw 0)) noK okT := .nil wrWin (by decide +kernel)
theorem sg_Wi : SegChk rWi rWo winWs winT winT1 (Ph.N.res (.gw 0)) inK inOk := .win wrWi (by decide +kernel)
theorem cp_Wo : CpChk rWo rC2 winWs winT1 (runT ++ ioT) (Ph.N.res (.gw 0)) outK outOk 3144 1760 36 1393 :=
  .win wrWo (by decide +kernel)
theorem c2_chk : C2Chk := ⟨_, wrC2, by decide +kernel⟩

end

end ProverAsm.Layout.FillJob.Keccak
