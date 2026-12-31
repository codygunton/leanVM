# The extra page of a segmented run

A guest loop run in parallel segments can leave the prover's memory one page (65536 cells) longer than the serial run
does. This test proves four small programs at rates 1 to 4 with one thread and with the whole pool, and checks that the
proofs are the same bytes and that `crates/verifier` accepts them. Run it after a change of
`crates/prover/lean_vm_core/src/cpu/segments.rs` or `execute.rs`: `./run.sh` (native build), `./run.sh tiers` (x86-64: each CPU tier).

It must exit 0 and end with `extra page: OK, 16 proofs equal and verified (native)` (`tiers`: 16 per tier the CPU runs).
Any `FAIL` line is a finding: the proofs differ, the verifier refuses one, or the runs no longer have the expected pages
or segments, so the test no longer shows what it should. It needs 2 threads or more.

- `extra_page.rs`: the programs, the loop of `cpu/segments/tests.rs`, as an example of `crates/dispatch`.
- `instrument.patch`: prints the pages and the segments; `run.sh` applies it to a temporary copy.
