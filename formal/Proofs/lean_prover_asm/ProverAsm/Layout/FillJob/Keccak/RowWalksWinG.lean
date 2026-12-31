module

public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG0
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG1
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG2
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG3
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG4
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG5
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG6
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG7

/-!
# `KECCAK`'s block closure: the rows' walks, the `r[]` `g_at`s' loads of `gpow[i]`

One walk from each cut `rGq i` of `Keccak.RowCuts`. Each ends at cuts, at the call of `OnceLock::initialize`, or at
the panics' calls.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module.
-/
