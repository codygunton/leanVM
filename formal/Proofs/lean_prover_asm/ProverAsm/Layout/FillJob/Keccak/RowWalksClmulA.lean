module

public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA0
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA1
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA2
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA3
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA4

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[0]` to `r[9]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 0 to 9.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module. The states'
terms are shared (`sym_walk_shared`): a product's partial products recur in its reduction.
-/
