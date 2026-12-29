# Decision packet: P.06 `executionSeed`, `completedEvents` and P.07 `finishFrame` (held, nothing applied)

Frozen: `drafts/wave0/Execution.lean`, sha256 `bf20649f8ba4`. Reasons for each change: `../FRAME-BRIDGE.md`. Base of the proofs: tip 130 (`bb08b27943`).
Label of all runs: kernel TC, heavy_decide native.

## Status (2026-12-29; parked by order, no more runs)

|What|Tree|Run, mode|Result|
|---|---|---|---|
|Part A, and part B's chain with `execute_once` (`OnceSeed`, `OfFrozen` and all that they import)|`79f512fb3eda` = tip 130 + `Execution.lean` + `proof/`|mergeevents-201 (with 200 for `OfFrozen`), `--kernel`|green, 2 of 2|
|`start`'s half (`StartSeed`)|`dff8d83d2216` = tip 130 + start-K ported + `start/` + `Execution.lean`|mergeevents-199, `--kernel`|green, 1 of 1, 656 compiled|
|Part B on tip 131 (`0db5b7944638`)|`05179d8f0b18`|mergeevents-202r, dev|**RED**, not repaired|

Tip 131 has E54's tied stops, which change signatures. Two files need a port, by reading of the errors: `Joined.lean` (`cold_joins`: `launch_joined_cold` takes `PoolInitIn` for `DfKept`) and `RealSeed.lean`
(`seed_in`: `seed_run`'s premises on the stops). The other red modules only stand above these two.

`start/`: apply the held package start-K (`drafts/start-port/packages/start-K`) to tip 130, then `start-K-to-tip130.patch` (11 files: three merges, one ambiguous name in eight files), then `StartTables`,
`StartRandom` in `Shim/P04/`, `RandomState` in `Shim/Start/Callees/`, `StartSeed` in `Execute/Wave0/`.

Reviewed: the single targets and the packet's first form (ReviewP06P07). NOT reviewed: `OnePass`, `RealSeed`, `OnceSeed`, `start/`, and this page.

**Two parts, kept apart.** Part A has what the OLD statements would need. Part B has what is proved at the REAL caller, for the call's own write set. Part A gives no credit for part B, and part B
does not make the frozen text true.

|File|Part|
|---|---|
|`Execution.lean`, `Execution.diff`|A: the old text with its smallest delta|
|`proof/Proposed.lean`, `proof/OfFrozen.lean`, `proof/Frozen.lean`|A: its proof; frozen → proposed|
|`proof/OnePass.lean`, `proof/RealSeed.lean`, `proof/OnceSeed.lean`; `start/`|B: the real caller|

# Part A. The old statements

## A1. The delta

|Text|Where|Finding|Implied by the frozen hypotheses|Closed by a producer?|
|---|---|---|---|---|
|`WalkIn stop x`|clause 1|E32, E31, E33|no|yes: `sizesBy_seedOf`, `WalkIn.first`, `WalkIn.at_mark`|
|`CallBounds` (`SizesBy c.x0`, `threads < 2^64`, `topoOff`, `planOff`)|clause 2|E31, E33, E55, E56, E57|no|`sizes`: yes, `sizesBy_seedOf`. The other three (G1): the landed `seed_run` gives them (`SeededCall.callBounds`); the FROZEN `executionSeed` does not|
|`HeadBounds`|clause 2, arm at 44|E38, E31, E33|no|first pass: yes, `headBounds_of_head` with `segRun_head`. **Later passes (G3): a condition.** `drops_head` needs `ReadsOff`, so it gives them only for `c.withW W` and `coldCtx`|
|`IN_TASK` is clear|clause 3, warm|E34|no|**a condition (G2).** `PoolAt.clear` holds only under `ReadsOff`, never in the frozen environment|
|the scratch line is in the write set|clause 3, cold|E35|no|**a condition (G4).** `coldLine_seed` needs that the seed's line is `ColdSite`'s|
|`ClaimRoom`: + 160|clause 3|S3|no|**a condition (G5), tied to P.08**: `PublicationStack.worker` needs the same + 160 (S4). Change both or none|
|`ImageBounds.roAlign`, `.topoWrap`|outer|E39, R10|no|producer exists (held, `drafts/w0-links`, LoadBind): `Wave0.Links.imageBounds`, from `ExecLoaded` on tip 131; and from `verifyX64Elf = ok` at e584b425c5. What remains: `ExecLoaded` for a process (H4)|
|`ImageBounds.extra`|outer|E40, E42, E47|no|producer exists (held): from `verifyX64Elf = ok` at e584b425c5 (LoadBind), `extraCode_sub` (C6FinishCaller). On the tip it needs `proverFunctions` there (G7)|
|`LinksBy s`|`finishFrame`|E31|no|yes: `LoopBy.pass`, `SizesBy.links`|

**The stop does not change.** `ClaimStop` keeps the guard (`AbortStop`, so RDI ≠ 0).

## A2. What is proved of it

- `completedEventsProposed` has ONE open condition, `ClaimsGuarded`: clause 3 with the frozen stop. `claimsJoin` proves the clause without the guard (`JoinStop`). Missing (E53, SegCallees-2): no
  vector of a claim asks for more than 2^63 bytes. The run's steps bound all vectors but one, a segment's EVENTS. For these the present premises give no bound.
- `finishFrameProposed`: no open condition.
- `completedEvents_of_frozen`, `finishFrame_of_frozen`: the frozen text gives the proposed one. **This shows only the direction of the change: the proposal asks no new fact of the code. It does NOT
  validate the new domain**: it does not say that the new premises can be met, or that a caller meets them. Table A1 has that, premise by premise. No real call was built in Lean.

## A3. Why the clauses do not compose (E58, new)

Clause 3 asks for the pool's site at 2006. Clause 2's conclusion says nothing of the pool, and its environment may write the pool's memory. So clause 2 → clause 3 has no proof in the old vocabulary, frozen or
proposed. The root of E58, G1 to G4, E41 and E43 is one thing: `SeedDispatchEnv` fixes `DispatchWrites`, the pool as it was at `execute_once`'s entry, and not the call's own write set.

# Part B. The real caller

## B1. The chain, at the call's own write set

|Step|Theorem|
|---|---|
|`execute_once`'s entry → the interpreter's call, with segments and without|`real_seed`|
|the call has its own write set (`OwnCall`): exactly what a dispatch writes of the pool that is in memory THERE|`ownCall_of_share`, from the landed `pool_of_call`|
|0 → 44|`segRun_head` (landed)|
|44 → 1873 → 2006 → (2028) → 2131 → 3625, for ANY pass of such a call; the receipts are the frozen `LaunchSeed`, `ColdSetupAt`, `JoinedEvents`|`pass_at_head`|
|all of it, for a first pass that dispatches|`real_pass`|

No theorem of this chain takes a premise on the pool's site, on `IN_TASK`, on the scratch line, on `threads`, `topoOff` or `planOff`: `OwnCall` gives them, and `real_seed` gives `OwnCall`.

## B2. The premises of `real_pass`: closed, or a condition

|Premise|State|
|---|---|
|`PublishStart`, `ExecuteOncePre`|the published run's call of `cpu::prove`; the premises of the landed `once_closed`. P.08 takes them|
|`ExecLoaded`|**a condition** for a process: P.03, blocked by H4|
|`StartProgram`, `ValidInput`, `mainFrame < maxCells`|the input; the last from `SerialRun.frame` in P.08's run|
|`RuntimeContracts`, `DfKept`, `EnvLookupSite`|approved contracts, and the obligation on the direction flag (E52)|
|placed code, `extraCode ⊆ fns`|the checked inventory (P.02). `extra`: proved at e584b425c5 (held); on the tip it needs `proverFunctions`|
|`Sl + 6128 ≤ Sc`, `Sc + 2096 ≤ Sw`, `Sc + 2096 + 128 + 232 ≤ S + 2688`|**a condition**: S3 with S4|
|`JoinStop → Stp`|**a condition** (E53): the chain ends at `JoinStop`, without the guard. With SegCallees-2's strong stop it ends at `AllocationAbort`, with the events' fact as the one condition|
|`ColdStop → Stp`, `StopsOk Stp`|the caller's stops; `SetupStop` in `ColdStop` says little until E54's repair|

## B3. E41 and E43 on the full caller path

|Run|In the clauses|In part B|At P.08|
|---|---|---|---|
|E41: `Plan::new` sets the pool up, then `segments::run` dispatches|no arm of clause 3|the FIRST pass: `real_pass`, for `OwnCall` takes the pool in memory at the call|all passes and the return: `segRun_once`, in `once_closed`|
|E43: the passes after a cold setup|no clause; `finishFrame` takes only the first merge after it|the dispatch that sets the pool up: `real_pass`, to 3625 of the rebased call. NOT the later passes|the later passes and the return: `segRun_libs` (`coldCtx`), in `segRun_once`, `once_closed`|

**So P.08 must take both runs from `segRun_once` / `once_closed`, not from P.06 and P.07.** The landed theorems have no case on the pool and no premise on it.

## B4. `executionSeed`, proposed: two held targets

|Conjunct|Target, proof|Against the frozen text|
|---|---|---|
|1, `start`|`StartSeedProposed`, `startSeed_proposed` (`start/StartSeed.lean`)|S2: `libcStack + 10608 ≤ S`. E24: `StaticsPre`. E25: `StartPlaced`. E37: `EntropyReturns` for `StartEntropy`: the return of `hashmap_random_keys`, itself a held proposal and the only new contract. The conclusion is the frozen `StartPostTables`|
|2, `execute_once`|`OnceSeedProposed`, `onceSeed_proposed` (`proof/OnceSeed.lean`)|the entry: `once_closed`'s premises (they have E27, E28 and E30's facts). The stop: the caller's `Stp` (E29). The conclusion: the call with its OWN write set in place of `DispatchWrites c pool T`; it gives clause 2's bounds (`SeededCall.callBounds`). The frozen `IsaTablesKept` is not in it; the landed `seed_end` has it|

- There is no frozen → proposed theorem for these: the entry is described in another way.
- **The two halves are not in one tree yet.** `start`'s proof needs the held package start-K (EnvVarDbg), which I ported to tip 130 (`start/start-K-to-tip130.patch`). It gives `start` its own writable statics (`Ctx.SM`). On the
  tip, `HoldEntry` and `HoldWarm` (the shared memory kept over `start`) use the old contract, and `cpu::prove`'s entry rests on them. Port these two files, then both halves can be one theorem.
  The work is not mechanical: the statics that `start` writes are in the shared memory that `HoldEntry` keeps.

# Part C. Two other designs (text only, not written in Lean as statements)

**C1. The environment is the call's own write set.** The three cuts stay. `DispatchWrites` goes away, and

```lean
def SeedDispatchEnv [Host] (c : SegRun.Top.Ctx) (cell : BitVec 64) (off Sd : Nat) : Prop :=
  (∃ (e : SegRun.Top.Ctx) (W : BitVec 64 → Prop), c = e.withW W) ∧ Leave.StartPre c ∧ PoolCall c cell off Sd ∧
    WordAt c.m0.dmem (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 0 ∧ ExecOnce.LinksStatic c.m0.dmem c.ma ∧
    RoOff c ∧ ScratchDtpoff off
```

This is `OwnCall`. `pool_exact` gives exactly its write set.

**C2. The contract that P.08 consumes.** Clauses 2 and 3 of `completedEvents` and `finishFrame` are replaced by one line, `ExecOnce.SegRunAtOnce Stp rt tls off S0 S x program σ0 H0 m0`. It is proved: `segRun_once`.

|  |A: smallest delta|C1: own write set|C2: whole function|
|---|---|---|---|
|Lines against the frozen 642|39 added, 7 removed|about 45: the definition, the seed's `seg` arm, the pool premises of clause 3, `SiteIn` in `JoinedEvents`|about 230 removed (from `JoinedSlots` on, but for clause 1), about 25 added|
|G1 `threads`, `topoOff`, `planOff`|premises|vanish|vanish|
|G2 `IN_TASK`|a condition|vanishes|vanishes|
|G3 later passes at 44|a condition|vanishes for `c.withW W`; `coldCtx` needs a second form of the definition|vanishes|
|G4 scratch line|a condition|vanishes (`PoolCall` has the line)|vanishes|
|E58 the clauses compose|no|yes, `pass_at_head`|no cuts|
|E41|not covered|covered|covered|
|E43|not covered|only with the `coldCtx` form|covered|
|S3 + S4, the image facts, the inventory|stay|stay|stay|
|The stop, E53|the open condition|the same|the same (`JoinStop → Stp`)|
|What a reader loses|nothing; but the statements are about an environment that no real call has|the named list of statics (`ReturnW`): the write set is "what a dispatch writes of this pool". No frozen → proposed theorem|the cuts at 2006, 2131 and 3625, so also the named receipts between the serial part, the workers and the merge; he reads `SegRunIn`, `CallShare`, `SegRunPostShared` in their place|

No design here makes the stop wider.

# Part D. Still without a proof, also at the real caller

1. **E53**: the events' vector. SegCallees-2 has the strong stop for all other places in work.
2. **S3 with S4**: the + 160 bytes in both budgets.
3. **`EntropyReturns`**: the return of the random leaf, with the panic question (D16).
4. **The join of `start` and `execute_once`**: `HoldEntry`, `HoldWarm` on start-K's contract (B4).
5. **`ExecLoaded` for a process** (P.03, H4). The link facts follow from it. `extra` on the tip needs `proverFunctions` there.
6. Part A only: G2, G3 (later passes) and G4 in the frozen environment. Part B does not need them.
