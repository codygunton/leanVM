# Conflict input for A's merge: `0db5b7944638` with fork main `4ca9c4636229`

Read-only comparison of texts by full declaration name (`git merge-tree`, 714 Lean files of `lean_prover_asm` and 12 other files in conflict; merge base `35c3eaa96484`). Nothing here was compiled. The lane A branch `515ff12ae76c` is not in this comparison: A merges it first, so some rows will change. A suggested side is a rule by directory, not a review.

## `conflicts.tsv`

One row per Lean file in conflict: 302 have the same declarations (docs or imports differ), 275 have a statement that differs, 82 only a proof, 45 are a superset on the branch, 10 a superset on main.

- `Trace/Append`, `Pool`, `Execute`, `DropGlue`: branch. Its append and `finish` take any set of stops (`Stp`, `AllocEnds`, `PoolWayNew`); main's text was cut from an older form with `AtStop` and `PoolWay`.
- `Layout/X64/Build`, `Layout/FillJob`, `Layout/TableFill`, `Witness/X64`, `Transcript`: main, which has the later commits.
- 39 files "by hand".
- **A side is not free**: `only_on_main` and `only_on_branch` list the names that taking the other side drops. With the suggested sides, 32 files drop a name of main (`GrowSpecIn`, `cell_abort`, `glueH`, `walkFrom_of_mem`, `memGrow_of_contracts`, …) and 31 drop a name of the branch. Those must be carried over.

## `split-modules.tsv`

202 modules exist only on main and repeat names of the branch: the parts that lane B cut (`…Def`, `…Part`, `…More`, `…Rest`).

- 191 are covered by the branch with equal text. After the branch's file is kept whole, such a module can go, and its importers import the owner in column 2. Compare column 2 first: a name alone is not enough.
- 11 need a decision: the columns `different_text` and `names_not_on_branch` name the declarations.

## Definitions to settle

- `Args.ArgsPre`/`ArgsSpec`: the branch adds the cursor's bound `< 2^60` and its only stop is a failed allocation. Main's `ArgsPreAbort`/`ArgsSpecAbort` say the same beside the old form.
- `HashTable.TablePost`: the branch's form is main's `TablePostRel` (`live.Perm`).
- `GrowOne.PostG`; `Segments.Inv.MergeInv`; `ClaimTls.TlsB`; `segCells_owns` and `owns_unique` (hypothesis `DispatchReady`; main has `E1Ready`).
- `FailStop`, `SpecOrFail`: owner on main is `Runtime/FailStop.lean`.
- `EvDrops.of_lib`: the branch's `Merge/MemCallees.lean` and the queue's `Merge/EvDropsOf.lean` both declare it.

## Trust and fixtures

The branch is older than main in `formal/Bridge`: main adds 58 files and changes 12 (`git diff --name-status`). Take main there. `formal/Spec` and `formal/Security` do not differ.

## P.07 callers on the branch

`SegRun.Top.segRun_once` (`OnceCallees`) discharges `MergeWrites`, `ArgsSpecAbort`, the four `Mem` contracts, `LinksRehashKept`, `LinksBy s`, `Layout`, `EntryPre`, `DispatchCounts` and `AtRan`. It takes `RuntimeContracts`, the placed codes, `DfKept`, three alignments, three stack bounds, `ValidInput`, `StartProgram` and the caller's stops. `finish_frame_of_pre` still takes `LinksBy s`, which the frozen `finishFrame` does not give.

`AtRan`, `SiteIn` with `PoolHeld`, and `LinksStatic` come from `Prep/JoinRan.launch_ran`, and from 1873 on from `Serial/Joins.ready_joined`; no premise there lacks a producer (read, not compiled).

Open above it, by a text search of the branch: `once_closed_in` (`ExecOnce/OnceClosed`) has no caller, and `SerialRun`, `OnceCode` and `ExecLoaded` have no producer.
