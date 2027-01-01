# Premises on a real run

A theorem on the pinned prover has premises on the state at a function's entry. This tool records real runs of the prover and evaluates the premises on them, in Lean. **A premise that `FAILS` on a real
run is a wrong text or a bug.** One that holds is evidence on these runs, not a proof.

```
./run.py new-row CONSTANT --id ID    # the file of a row, with a line for each premise
./run.py complete                    # each premise of each theorem has exactly one check
./run.py record --own NAME --rows ID # your own records, with the stops of your rows
./run.py check  --own NAME --rows ID # one line for each premise: row, trace, premise, answer, reason or values, ghosts; then one line for each row
./run.py test                        # the tool's own test: known false premises must fail
```

First build the Lean program: `lake build realrun` in `lean_prover_asm`; `./run.py --help` has all commands. The answers: `holds`, `FAILS`, `not checked` (what no run can show: a contract over all states, a
free predicate, a ghost with no chosen value), `not reached` (the run has no such state), `not recorded` (the record was made without this stop, or for another place, order or `alone` than the row asks for now).

**A row with traces of its own** (`traces := ["twice"]`) is about a state that no standard trace has. `check` without a trace's name takes these for it, and its score names them: `1/1 on twice`. `record` without a name
does not make them: name the trace (`record twice --own NAME --rows ID`). If the record is missing, each premise is `not recorded` and the row has not passed.

**The records** are outside the repository, in `$REALRUN_RECORDS` (or `~/.cache/leanvm-realrun`). They hold a process's whole memory and never enter Git; the program starts with an empty environment.
`traces.json` has the three standard traces, which every row without traces of its own is checked on, and special ones, for a text that needs a failure, a stop or a cold start. `guests/guests.sh` writes their inputs; the folder `elf/` has
the linked test programs (`wave0.elf`, and `twice.elf` of `guests/twice.c`). `FORMAT.md` has the format. `record.py --calls SYM` lists the places that call a function of the C library, and
`record.py --stop PLACE` makes a single record.

**Several workers at once.** `RECORDS/TRACE` is shared: all stops of all rows on the main branch, and only its owner writes it (`record --shared`). For a new stop, `record --own NAME --rows A,B` writes
`RECORDS/w/NAME/TRACE` with the stops of these rows, and `check --own NAME --rows A,B` reads it. A row whose stops the shared record has needs no record of its own. `check` reads each record with the image for the checkout's own function lists, so a list that changed since the run makes no record old; a record of another program is refused. The answers of all go to one pair of files,
`RECORDS/results.tsv` (a line for each premise, with the time) and `RECORDS/rows.tsv` (row, work IDs, theorem, `passed` | `partly` | `failed` | `nothing to run` | `not yet run`, score, traces that fail, traces not
reached, number of premises not checked, time, keys, theorems of `by theorem`, check_hash, the commit whose check ran, with a `+` if its code had changes, and the row's file). The last three are in each line of `results.tsv` too. `check_hash` is over the definitions that the row's checks reach and the statements of their lemmas (`cli/CheckHash.lean`): a review of the checks holds as long as it stays.
`complete` notes the hash of the file with the theorem's statement. If the draft in `RECORDS/drafts`, the file here or the one on the main branch is another one later, the row is `stale text` until `complete` has compared it again. A row has not `passed` if its keys are not `ok`, or if a check that saw the record answered `not checked`.

## A new row

1. `./run.py new-row CONSTANT --id ID --work WORKID --stop SYM`: `CONSTANT` is the theorem, or the definition that is its statement. It needs the compiled module and names the build if it is missing. It
   writes `ProverX64V3Clmul/Runtime/RealRun/Rows/ID.lean`. In it you fill the sentences marked TODO, the stops, and each `.todo KEY`.
2. `stops`: each place as a symbol with a directive's index in the ingested code (`directive`), the number of the arrival (`nth`), and for a second state `after` and `sameThread`, or `ret` for the call's
   return. The `id` is the place written out, so two rows with one place share the stop.
3. `premises`: `.todo KEY` becomes a check. `atStop KEY stop fun s ↦ …` reads the state, `atHost` needs the addresses too; `placedPremise KEY sym` and `codeAt` are for `Placed`; `gotRow` has all premises of a
   call through the GOT, and its last argument is the list of the callee's own premises, a function of the state's symbols (`fun _ ↦ []`: none). Read registers by `s.reg .rdi`, memory and labels by the checks
   of `Kinds.lean`, `State.lean`, `Rt.lean` and `Check.lean`. `PoolKit.lean` has the premises on the runtime, the pool,
   the workers' scratches and read-only data (`RtPre`, `PoolReady`, `RodataSafe`, `RegionsRo`, `ScratchPre`, `PanicFree`, `SharedApart`). Examples: `Rows/KeccakF.lean` (one stop), `Rows/GotMem.lean` (two stops of
   one call), `Rows/C1_05.lean` (a pool). **Take the call that the theorem is for**: the first arrival at a function can be on a worker, where a dispatcher's contract is false and another one is meant.
   **Each check needs a lemma that its `true` gives the premise**, of the theorem's own text and with the same ghosts. A check without one sets `proved := false`: its `true` is `not checked`, its `FAILS` stays. This is so above all
   for a check that changes the state it reads (another stack, other threads or blocks, the `rseq` bytes). State the value of each ghost in the second field.
   Read labels by the host's instance (`letI : Host := h`) and the code by `codeAt`: their tables are made once (`Cache.lean`). A table of your own is bound with `let` and is no argument in `[…]`, or the
   compiler makes it again at each use.
4. What no run can decide is `.notChecked KEY reason`; the reason says why. A premise with a ghost for which the record has no value is `not checked`, never `FAILS`.
5. Build, `complete`, `record`, `check`.

**Keys** (`cli/Premises.lean`). `complete` compares the names of the checks with the premises of the theorem as Lean has it. One check can have several keys, `"A & B"`. A key with parts (`A`, `A.x`, `A.y`) is covered by
one check of `A`, or by a check for each part; `.notChecked "A"` is refused if a part of `A` could be checked. A check that is no premise has the name `"+ text"`. The list of `claims` in the
file's head is what the program did not read: a premise can hide there. **A premise of the kind `plain` that is not checked is `OPEN`, and the row has not passed**, unless its reason begins with `free: ` and names the variable
that no run fixes (`free: rt.budget`); these are `look:` lines, for the reviewer. "No check yet" is an open premise, and `.todo` says it better.

**A premise that a theorem gives.** Where no stop shows the state (the second dispatch of a loop, a worker's claim), `Premise.byTheorem KEY THEOREM NOTE ENTRY` checks the entry premises `ENTRY` of `THEOREM`, which is on the main branch, on the
same record. The answer is `not checked`, reason `by theorem THEOREM; NOTE`; the note says what is left (`first dispatch only`). It never counts as `holds`, and the row is `partly`. `rows.tsv` names these theorems in its last column.

**A statement on the model alone** (no state of a run in it): no stops, each key `.notChecked KEY "a statement on the model"`; the result is `nothing to run`.

**A statement that is only a draft.** `./run.py draft FILE…` compiles the draft's text (and the drafts that it imports, from the same folder) into `RECORDS/scratch`, outside the repository, for this checkout alone; then `new-row` and
`complete` find its constants. The row's file names the constant as text only, so it can be committed. Never commit the draft with it.

`RealRun/Rows.lean`, the list of the rows, is written from the files in `Rows/` (`scripts/rows-gen.py`) before each build. It is not in git.

## The kernel's own writes

Between two stops the kernel writes 28 bytes at `fs_base - 352` of a thread: its `rseq` block, with the number of the processor that it runs on (glibc registers the block; `__rseq_offset`, `__rseq_size`). If
the thread moves to another processor, some of these bytes change, and no code of the process wrote them. This is so for the arriving thread and for each other thread, whose block is near the top of its stack.
A premise that no other byte changed since the stop `s1` is about what code writes. Its check reads `s.keepRseq s1` (`RealRun/Rseq.lean`) in place of `s`: the same stop with the blocks' bytes as at `s1`. Use this one mask in every
row, and do not leave out a whole stack for these bytes.

**The other threads' writes** are not the kernel's: an idle pool may still write a few words after a dispatch's end. The texts on one thread's steps are about a view in which these writes happen at the next dispatch. `Idle.lean` has the one set that
a check may leave out for it, the thread model's `IdleBytes`, and `offIdle` does it: the recorded state is checked first, then the one without the kernel's writes (`holds of the masked state`), then the view (`holds of the view`). These two are
`not checked`, never `holds`. A difference outside the set is `FAILS`. `alone := true` holds the other threads still from `after` to the stop (FORMAT.md); use it only where another worker works on a job of its own, and say so in the ghosts.

## What a record makes true by construction

- The `Host` of a record has the pinned code at the addresses and with the sizes of the linked file. That the process's memory has this code is a premise of its own, checked on the bytes.
- The address of a library function comes from `dlsym` in another process, not from the GOT slot.
- The live blocks are those that the C library gave to the prover's code since the call of the entry, seen call by call.
- The runtime's state `σ` is chosen from the record (`Stop.σ`, `Rt.lean`): `live` is the traced blocks, `own` the data regions that are neither the program's file nor a stack, less the live blocks,
  `tls i` the threads' FS bases. So that `own` has no byte of a live block, of a stack or of a GOT slot is true by construction; that the live blocks are mapped, apart from each other and from the slots, and
  that the slots hold their functions, is checked. The runtime's invariant `Inv` is a free predicate and never checked.
