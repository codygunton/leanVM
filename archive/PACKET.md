# HELD: two read-only tables may share bytes in the commit preconditions

Base: fork main `ee3ac64876b92cee692e5e1971ff98f4ea947f55` (it is still the tip). `statement.diff` changes one trusted file: `formal/Bridge/ProverAsm/Statement/Commit/X64.lean`. Nothing on main changed.

## Decision request

Approve `statement.diff`: four clauses change from `Regions` to `RegionsRo`. `RegionsRo` is on main already (line 133; `OodPre` uses it). No new trusted definition is necessary.

| Precondition | Old clause | New clause |
|---|---|---|
| `StandardPre` (567) | `Regions σ m S (result :: tables)` | `RegionsRo σ m S [result] tables` |
| `TransformPre` (1154) | `Regions σ m S (a.regions … ++ tables)` | `RegionsRo σ m S (a.regions …) tables` |
| `RowsPre` (1260) | `Regions σ m S (rowsRegions … ++ tables)` | `RegionsRo σ m S (rowsRegions …) tables` |
| `CommitPre` (1395) | `Regions σ m S rs` | `RegionsRo σ m S rw tables`; `rw` is `rs` without the tables |

Each docstring gets the sentence about shared tables.

## Reason

The linker of `wave0.elf` (sha256 `f5710578a8ca…`) gave equal constants one address. Ten pairs of `commitTables` are equal regions: six pairs 615/638, the pair 615_15/747_0, and three pairs of 635_0, 636_0, 637_0. So the present `CommitPre` is false there (checked: `commitPre_not`, commit `06018388f6eb`; `commit_not` here). The pair 615_15/747_0 is in `standardTables`, and 635/636/637 are in `runLayersTables` and `transformTables`. So the other three clauses fail too (reading of the lists).

## What stays

- Each table stays off the stack, off the GOT slots, not the runtime's, and apart from each region of `rw`.
- **Vtables and the round constants stay in `rw`.** They are pairwise apart, and apart from each table.
- `tls_index` regions are not in these four clauses, before or after. They are only in `OodPre`'s read-only list, which does not change.
- `TablesAt` (bytes and alignment), `ScratchPre`, `PanicFree`, `RodataSafe`, `FragmentFrame`, `RegionsApart (loc.frame m) rs` do not change. The code has no region in these clauses, before or after.
- Byte agreement needs no clause: `TablesAt` for all tables gives it (`tables_agree`).
- Disjoint tables stay accepted.

"Compatible" has ONE definition, also in FGWalkP06's packet: `NativeRustcX64.BinaryBridge.TablesAgree`, `Elf/X64/SharedTables.lean` (proof side, draft `w1l-tablero`). `tables_agree` states its body, with `a = (addrOf l).toNat`.

## Differences from the held text (`e584b425c5`)

Same: the use of `RegionsRo` in the four preconditions, with vtables and round constants in the writable list.
Not taken, because this cause does not need them: `claimOnceSlot`, `IN_TASK`'s byte, `inlineDispatchRegions`, the `tls_index` regions, the region of the stack argument, `InlineDispatchPre`, `ScratchDtpoff`, `CxaThreadAtexitLinked`, `StackOffLive`, `HeapIgnores`, and `absorbTables` in `commitTables`. In `OodPre`, main's text stays: it has vtables, round constants and `tls_index` in the read-only list, and the held text has them in the writable list.

## Checked lemmas

Ordinary `--kernel` runs, not strict. No `heavy_decide` is in the files. The four modules and no others compiled. `ProposedPre` is green in `publishp08-4` (its three other targets were red: my missing import, and `tauto`, which is not available); the other three are green in `publishp08-5` (3 of 3).

| Lemma | Fact |
|---|---|
| `regions_iff_ro` | `Regions (A ++ ts ++ B)` is `RegionsRo (A ++ B) ts` and `ts` pairwise apart. The change drops exactly this fact. |
| `standardPre_iff`, `transformPre_iff`, `rowsPre_iff`, `commitPre_iff` | old precondition ↔ new precondition and its tables pairwise apart. So OLD gives NEW: no caller loses. |
| `tables_agree` | `TablesAt` gives equal bytes at each shared address |
| `commit_ro` | the new `CommitPre` clause holds at the file's addresses of all 32 tables, 7 vtables and the round constants, with a chosen message, frame and stack |
| `commit_not` | the old clause fails at the same addresses |
| `shuffle_tables` | the three shuffle tables hold their bytes in one memory, all at `0x178120` |
| `writable_refused`, `writables_refused` | a writable region over the shared table is refused; two writable regions with a common byte are refused |

`src/` holds what can land (`RegionsRoTables.lean`). `check/` is only for this packet; `ProposedPre.lean` is generated from the diff.
Satisfiable: main's witnesses `standard_pre`, `transform_pre`, `rows_pre`, `commit_pre` and OLD → NEW give states of the new preconditions (reading of the witnesses on main; the lemmas are checked). Those states have disjoint tables. **Not made:** one full `CommitPre` state with shared tables; `commit_ro` is only its region clause.
In `commit_ro`, `__tls_get_addr` has slot `0x1000`, my choice: the file has no slot for it.

## Consumers

**By reading, not by compile.** A compile needs the changed Bridge file and its full cone. Paths are in `formal/Proofs/lean_prover_asm`; `K/` = `ProverAsm/Commit/X64/Keep/`, `T/` = `ProverX64V3Clmul/Ntt/Transform/`.

### Uses table–table apartness: the statement or proof changes

| Place | Change |
|---|---|
| `K/Transform.lean:522` `start_pairwise`, used at `:720` in `call_regions` (`:669`), then `transform_preAt` | conclude `RegionsRo`; drop the pairs of tables; message × table by `cross'` |
| `K/Call.lean:173` `regions_slot`; users `K/Std.lean:117` (tables), `K/New.lean:190` (round constants) | add the `RegionsRo` form for `Std`; `New` keeps `Regions` (only one region) |
| `ProverAsm/Commit/X64/StandardStatement.lean:36, 56` `StdPre`, `of_pre` | its copy of the clause becomes `RegionsRo`; use `RegionsRo.mono` |
| `ProverAsm/Contract/Prove/LateStart.lean:57` `CommitLink`; `:377`, `:554` | its pairwise fact becomes `RegionsRo`'s; it is false on `wave0.elf` today |
| Pass `CommitLink` on: `EndLink.lean:34`, `ToOod.lean:117, 185, 219, 265`, `ProveToOod.lean:65`, `Witness/LinkPlaced.lean:65`, and `06018388f6eb`'s `commitLink_of_layout` | follow the new shape |

These proofs only MAKE a callee's old clause, or pass it on. I found no walk of machine code that needs two tables apart: the walks only read them. So each callee's contract stays provable with the weaker precondition (reading).

### Uses argument × table, entries or membership: the meaning holds, only the destructuring changes

Use `RegionsRo.entry`, `cross`, `cross'`, `pw`.

- `CommitPre`: `K/Inv.lean:408, 421`, `K/Call.lean:97`, `K/CallMem.lean:149`, `K/New.lean:160`, `K/PoolOff.lean:141, 161, 325`, `K/PubRun.lean:98`, `K/ReadStart.lean:210`, `K/Transform.lean:338, 488, 507`, `Ood/Entry/FromStart.lean:143`, `Ood/Entry/Lend.lean:152, 171`.
- `StandardPre`: `StandardFrame.lean:164`, `StandardRo.lean:54`, `ProverAsm/Contract/Commit/Standard.lean:48`.
- `RowsPre`: `Rows/BrLink.lean:209, 407`, `Rows/DeepWords.lean:63, 90`, `Rows/Link.lean:105`, `Rows/SubsRun.lean:100`, `Rows/WholeFacts.lean:142`.
- `TransformPre`: `T/Facts.lean:117, 173`, `T/PoInline.lean:125, 141`, `T/PoGather.lean:129`, `T/PoGathered.lean:52`, `T/DpArgs.lean:200, 257`, `T/TpReturn.lean:100`, `T/TpPool.lean:99`, `T/TpJob.lean:191`, `T/WpAfter.lean:167`, `T/WpInline.lean:128, 225`, `T/WpGather.lean:241`, `T/HaEnd.lean:166`, `T/HaSite.lean:77`, `T/MdRecord.lean:69`, `T/Tls1.lean:193`, `T/GaStep.lean:204`, `T/GaShare.lean`, `K/JReady.lean:43`.

`Rows/SubsRun.lean:100` was not read to its end.

### Witnesses

`ProverAsm/Witness/Commit.lean` (`standard_pre`, `transform_preAt`, `rows_pre`, `commit_pre`), `CommitMerkle.lean:432`, `TransformTwo.lean:331`, `RowsTwoPre.lean`, `CommitTwo.lean`: build `RegionsRo` in place of `Regions` (`RegionsRo.of_regions`; `regions_iff_ro` for `CommitPre`).

### Not affected

The Merkle `absorb` contracts and `Statement/Bus/X64.lean`, `Statement/Whir/X64.lean`: they have no pair of tables, or no overlap in this file. `LinkOk.groups` is a different, proof-side premise.

## If it lands

- `loc.py`: this Bridge file has 798 code lines now and 801 after (measured with `code_lines`). So `README.md:65` goes from `26,815` to `26,818`. Spec and Security do not change.
- `LIMITATIONS.md`: no text there is about this clause (text search), and no new assumption comes in. No edit.
- The diff and the repairs of the first table and of the shapes must land together. The first check is the cone of `Statement/Commit/X64.lean`.
