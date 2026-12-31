module

public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC0
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC1
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC2
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC3
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC4

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[20]` to `r[29]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 20 to 29.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module. The states'
terms are shared (`sym_walk_shared`): a product's partial products recur in its reduction.
-/
