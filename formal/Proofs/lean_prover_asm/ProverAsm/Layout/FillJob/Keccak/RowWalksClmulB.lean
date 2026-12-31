module

public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB0
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB1
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB2
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB3
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB4

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products of `r[10]` to `r[19]`

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls), indices 10 to 19.

Then each walk passes its check of `Keccak.RowRuns`, here because the kernel reads the walks' states only in this
module. The states'
terms are shared (`sym_walk_shared`): a product's partial products recur in its reduction.
-/
