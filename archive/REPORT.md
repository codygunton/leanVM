# `P05TableFillReturn` (P.05)

Main: `ddfa6dc5011fce4dae9fea22779eefa7e7c0ced9` with the generated overlay.

## Answer

- The proof of the text from its own premises is not possible with the checked fills. The fills' contract needs `TableFill.Entry`. The text gives `TableFillPre` and `PoolPlacement`.
- `Entry` has 14 fields that `TableFillPre` does not give. `FillGap` names them (`src/ProverAsm/Layout/TableFill/OfPre.lean`).
- One field is a real hole of the premise, not only of our proof: nothing keeps the calling thread's `IN_TASK` byte off the fill's windows.
  - `TableFillPre` (`Contract/Layout/BuildCallees.lean:361`) lists the windows and `filled` as the written bytes, but not `IN_TASK`. `Entry.wsPw` and `Entry.wsNw` (`Contract/Layout/TableFill.lean`) speak of `Call.ws`, which has all three.
  - `ThreadWord` (`Bridge/ProverAsm/Statement/Runtime/Tls.lean`) gives the thread 0 its `WORKER_ID` only. `PoolPlacement` does not name `IN_TASK`.
  - The text's return asks that `IN_TASK` is `0` and that each window holds its column. In a window that covers `IN_TASK`, the column's byte there must then be `0`.
- No full state is built that meets every premise and has this overlap. So this is no disproof of the text.

## Checked lemmas on the hole (`PoolEntry/FillInTask.lean`)

- `tableFillPre_in_window`: from a state with `TableFillPre`, each window byte `q` that is `0` gives a block `tb'` with `tb' + IN_TASK = q`, `TableFillPre` at `tb'`, and not `FillGap`.
- `inTask_column`: if `IN_TASK` is byte `j` of a window that holds its column, and `IN_TASK` is `0`, then byte `j` of the column is `0`.
- Limit: the text also asks `sc.tbs 0 = tb`. The first lemma keeps `sc`, so it does not keep this equation.

## The conditional form (`PoolEntry/Fill.lean`)

- `p05_tableFillReturn_gap : P05TableFillReturnWith FillGap ...`: the text with `FillGap` of the call as one more fact.
- `p05_tableFillReturn_entry`: the same with `Entry`.
- `p05_tableFillReturn_of`: the text itself, if each call that meets its precondition has `FillGap`.
- This is a port of `drafts/w0-fillentry`. There is no new walk. Its claim refactor is on main now (`FillClaimIn.claimAt`, `FillClauseAt`).

## Who gives the 14 fields at the real call

All from `fill_entry` (`Layout/X64/Build/S4/Entry.lean:313`), which proves `Entry` from `BuildPreAt`, `SG`, `RowS` and `FillRegs`.

| field | source in `fill_entry` |
| --- | --- |
| `wsNw`, `wsPw` (with `IN_TASK`) | `ws_layout` (`S4/Entry.lean:227`) |
| `wsUse` | `ws_ok` (`S4/Bytes.lean:244`) |
| `src` | `reads_cls` (`S4/Bytes.lean:400`), `gb_usable` (`:169`), `JobByte.back`, `JobByte.gt` |
| `rowsLe` | `BuildPreAt.rowsFit` |
| `keccakIn` | `keccakInputsOf_size` (`Contract/Layout/Build.lean:253`) |
| `built` | `BuildPreAt.tablesBuilt`, `gpow_same` |
| `selfReads` | `arith_of` (`S4/Entry.lean:210`) |
| `scr` | `stack_firm` (`Build/PastL.lean:340`) |
| `rodNw`, `gbRod` | `BuildPreAt.rodataPlaced`, `gt_off` |
| `tlsNw`, `ctxNw`, `wslNw` | `BuildPreAt.entry`, the frame, `H.nw` |

The build uses `fill_entry` directly (`S4/FillCall.lean:293`, `:527`; `S4/ColdStep.lean:329`). It does not use the text.

## Runs

All `--kernel`; `heavy_decide` is `native_decide`. My files have no `heavy_decide`, so no strict run is necessary.

| run | targets | tree | END |
| --- | --- | --- | --- |
| atranof-31 | `FillStatement`, `FillPart`, `FillInTask` | a00e79548142 | 7 compiled, 1 failed (`FillInTask`): `f1.txt` |
| atranof-32 | `FillInTask` | 47c31878e4bc | 1 compiled, 0 failed: `f2.txt` |
| atranof-33 | `Fill` | 47c31878e4bc | 25 compiled, 1 failed (`Fill`): `f3.txt` |
| atranof-34 | `Fill` | a8756a8cf5d8 | 1 compiled, 0 failed: `f4.txt` |

## Own errors

- atranof-31: two names in `FillInTask` were wrong or not opened.
- atranof-33: a pattern `-` in an `intro`, which that tactic does not take.
- My local count said 226 modules for `Fill`. The lane compiled 26. The local count does not see all of the lane's cache.
