# Premises on a real run

A theorem on the pinned prover has premises on the state at a function's entry. This tool records real runs of the prover and evaluates the premises on them, in Lean. **A premise that `FAILS` on a real
run is a wrong text or a bug.** One that holds is evidence on these runs, not a proof.

```
./run.py record [TRACE …]     # runs the program, with all stops that the rows ask for (the largest trace takes minutes)
./run.py check  [TRACE …]     # one line for each premise, tab-separated: row, trace, premise, answer, reason or values, chosen ghosts
./run.py test                 # the tool's own test: known false premises must fail
```

`--rows A,B` takes some rows only. The answer is `holds`, `FAILS`, `not checked` (what no run can show: a contract over all states, a ghost with no chosen value) or `not reached`. The lines
are in `results.tsv` of the records too. First build the Lean program: `lake build realrun` in `lean_prover_asm`.

**The records** are outside the repository, in `~/prover-fv/inputs/records` (or `$REALRUN_RECORDS`). They hold a process's whole memory and never enter Git; the program starts with an empty environment.
`traces.json` has the three standard traces, which every row is checked on, and special ones. `guests/guests.sh` writes their inputs; the folder `elf/` has the linked test programs (`wave0.elf`, and `twice.elf` of
`guests/twice.c`). `FORMAT.md` has the format. `record.py --calls SYM` lists the places that call a function of the C library, and `record.py --stop PLACE` makes a single record.

## A new row

One file in `ProverX64V3Clmul/Runtime/RealRun/Rows/`, and its name in the list `rows` (`RealRun/Rows.lean`). Import `RealRun/RowKit.lean`. Take `Rows/KeccakF.lean` as the
example (one stop), or `Rows/GotMem.lean` (two stops of one call).

1. `stops`: each place as a symbol with a directive's index in the ingested code (`directive`), the number of the arrival (`nth`), and for a second state `after` and `sameThread`, or `ret` for the call's
   return. The `id` is the place written out, so two rows with one place share the stop.
2. `premises`: one for each premise of the theorem, and for each part of the precondition inside a conclusion `Spec …`. Read registers by `s.reg .rdi`, memory and labels by the checks of `Kinds.lean`,
   `State.lean` and `Check.lean`. For a `Placed` premise take `placedPremise` and `codeAt`.
   **Each check needs a lemma that its `true` gives the premise.** State the value of each ghost in the second field.
3. What can not be decided is `.notChecked name reason`. Never leave a premise out.
4. `run.py record --rows ID`, then `run.py check --rows ID`. That replaces the records: record all rows again at the end.

## What a record makes true by construction

- The `Host` of a record has the pinned code at the addresses and with the sizes of the linked file. That the process's memory has this code is a premise of its own, checked on the bytes.
- The address of a library function comes from `dlsym` in another process, not from the GOT slot.
- The live blocks are those that the C library gave to the prover's code since the call of the entry, seen call by call.
