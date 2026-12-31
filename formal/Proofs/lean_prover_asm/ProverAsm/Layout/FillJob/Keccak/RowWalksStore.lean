module

public import ProverAsm.Layout.FillJob.Keccak.RowWalksStore0
public import ProverAsm.Layout.FillJob.Keccak.RowWalksStore1
public import ProverAsm.Layout.FillJob.Keccak.RowWalksStore2
public import ProverAsm.Layout.FillJob.Keccak.RowWalksStore3

/-!
# `KECCAK`'s block closure: the rows' walks, the column stores

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls.

Then each walk passes its check of `Keccak.RowStore`.
-/
