# E53 = E26: the strong stop of a claim of `segments::run`

Tip and base c1a9e0083c92. Rules 015a412616344eb50d6608bae46516badf6fd4232545f607ca5fa6ea22e6a44e. All below is by reading and arithmetic; no Lean run yet.

**Form.** `AllocAbort st := AtAllocFailure st ∧ AbortStop st` (landed). `RunCfg.Ok.stop` asks only for it; `.Stp := AllocAbort` in the claims' runs; `JoinStop := AllocAbort`.
**Join.** No field of the drain contract is missing: `StopsOk`'s first alternative (`∀ st, stop st → AbortStop st`) needs no `resume_unwind`.

## 1. The inequality, from the code

`finish_grow` accepts a layout exactly when `size * new_cap + align ≤ 2^63` (`FinishGrow.cOk_spec`, `cOk_of_le`: the test against `2^63 - align`). `grow_one` asks for `new_cap = max (2 c) 4`.
Events: size 32, align 8: `64 c + 8 ≤ 2^63`, so `c ≤ 2^57 - 1`, so **the old block is shorter than 2^62 bytes** (`32 c < 2^62`). This is exact in both directions for c ≥ 2.
Your form `32 * 2c ≤ 2^63 - 1` gives the same c. The capacities are 4 * 2^k, so the first failure is at c = 2^57: old block 2^62 bytes, request 2^63.

## 2. Do the present facts already bound the old events block? No, as far as I found

|Fact|What it gives|
|---|---|
|`LiveMapped`, `NoWrap`|fewer than 2^63 bytes, ends below 2^64|
|the hole `[2^62, 2^63)` is not mapped (`HoleUnmapped`, `HoleKept`)|a block below the hole is shorter than 2^62: the bound holds there. A block above 2^63 can have 2^62 bytes|
|disjoint blocks, stack, image, GOT, the runtime's memory|they do not have to be above 2^63, and the space there is 2^63 bytes: 2^62 is free. So no contradiction|
|the history of the growth|`realloc`'s contract lets the new block use the old block's bytes, so both need not be live together. Even if both are live, 2^61 + 2^62 < 2^63|
|the loader model|addresses are rebased modulo 2^64: a low load address says nothing about the model's address|
|steps (at most 2^27) and events for each step|see 3: the bound is 2^65|
|the merge's replay|it comes after the claim; it does not limit the claim's list|

The end statement takes ANY runtime with `RuntimeContracts` (`RuntimeOk`: `∃ rt`), so only a fact in these contracts could help, and the contracts have no such fact.

## 3. How many events: an upper bound, NOT a counterexample

2^27 steps * (2^32 - 1) hints at one pc * 64 cells of a `Log2Ceil` < 2^65 events. **This is only what the premises permit.** `observe` pushes an event at each read of a foreign unwritten cell, also a second time.
**A candidate input** (not built): a loop with one witness pop for each iteration, frames reserved before, 2^31 hints `Log2Ceil` (`nbits` 64, `floor` 0) at one pc that read the same 64 heap cells, which nobody writes, and put the
same value 1 in one cell of the frame. This is 2^37 events for each iteration: 2^20 iterations in one claim give 2^57.
**Open:** no run can show it (2^57 events), and a proof needs the model's walk over a symbolic loop, plus a runtime that hands out 2^62 bytes. I do not claim that it is reachable.

The other vectors have a bound from the steps (needed: `size * c < 2^62`):

|Vector (bytes)|Bound on the length|
|---|---|
|pending (8)|at most `nbump` < 2^8; `row` empties it|
|fixups (12)|17 for each step: < 2^32|
|row chunks, also the KECCAK rows' (24)|at most the steps, 2^27|
|KECCAK lanes (200)|at most the steps, 2^27|
|links of a cell (4)|4 for each step: 2^29|
|spread's stack (4)|`todo.length + linkedCount` does not grow: about 2^32|

## 4. The one premise, if the operator agrees

`SmallLive rt`: **each block that this runtime handed out and that is live has fewer than 2^62 bytes.** Proof side only. It is a length, not an address. No change of `LiveMapped` or of an allocator contract.
How the chosen host supplies it: a live block is mapped memory of the process. User space on x86-64 Linux has 2^47 bytes (4-level page tables; 2^56 with 5 levels), so no block is that long; `malloc` returns null for such a size.
It is a fact of the kernel and glibc, not of the pinned code: it must be named in the theorem that uses it.

## 5. Order of the work

1. The chain with `SmallLive`: strong stop, leaves, claims, `JoinStop`. `SmallLive` is only in the claim's ghost run (`RunCfg.Full`), not in `RunCfg.Ok`: the sequential proofs do not get it.
2. `growOne_fit`: the leaf's contract with the LOCAL hypothesis `size * cap < 2^62` at the call. `growOne_L` is `growOne_fit` with the hypothesis from `SmallLive`.
3. Then each bounded vector's site takes `growOne_fit` and gives the hypothesis from the step count, one vector at a time. In the end only the events use `SmallLive`.
4. Names in the error texts: function names (none in `shimRepr`) and stream names (< 2^32 bytes) are below `FStop`'s 2^60. No premise.
