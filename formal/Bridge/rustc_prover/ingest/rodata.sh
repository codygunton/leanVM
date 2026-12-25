#!/usr/bin/env bash
# The read-only data the prover's entry points read (`rodata-closure.py`) against the Lean table lists: the report of the
# pinned assembly (`../build.sh` writes it) on standard output, and with `--check` a failure when a contract
# `rodata-contracts.json` marks `clean` has a label its closure reads missing from its lists or an alignment mismatch.
# The tables' alignments and bytes are the Lean values `dump-tables` prints (`Proofs/lean_prover_asm/cli/DumpTables.lean`,
# `lake build dump-tables` in the package first, or `DUMP_TABLES=path`); `--check` also fails when a table's bytes or size
# differ from the assembly's data under its label, and when a label of a Lean list has no contract entry; it needs the
# executable. The jump tables the proofs state are `cli/DumpJumpTables.lean`'s (`lake env lean --run`, in the package,
# after building its `roots`), joined to the dump: `--check` fails when one differs from the assembly's entries in order.
# With `--check --mutation-tests`, once the check has passed, `rodata-closure-test.py` runs on the same dump, its output on
# standard error: the script fails when the check accepts a mutant.
# Usage, from anywhere: ingest/rodata.sh [--check [--mutation-tests]]
set -euo pipefail

mutation_tests=
if [[ $# = 2 && $1 = --check && $2 = --mutation-tests ]]; then
  mutation_tests=1
elif [[ $# -gt 1 || ( $# = 1 && -n $1 && $1 != --check ) ]]; then
  echo "usage: $0 [--check [--mutation-tests]]" >&2
  exit 2
fi

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
asm=$here/../shim/asm/prover-x86v3clmul.s
[[ -f $asm ]] || { echo "rodata.sh: no pinned assembly at $asm (run ../build.sh)" >&2; exit 1; }
dump=${DUMP_TABLES:-$here/../../../Proofs/lean_prover_asm/.lake/build/bin/dump-tables}
tables=()
if [[ -x $dump ]]; then
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  "$dump" > "$work/tables.tsv"
  (cd "$here/../../../Proofs/lean_prover_asm" && lake env lean --run cli/DumpJumpTables.lean) >> "$work/tables.tsv"
  tables=(--tables "$work/tables.tsv")
elif [[ -n ${1:-} ]]; then
  echo "rodata.sh: no dump-tables executable at $dump (lake build dump-tables in Proofs/lean_prover_asm)" >&2
  exit 1
fi
python3 -B "$here/rodata-closure.py" "$asm" --check "$here/rodata-contracts.json" "${tables[@]}" ${1:+--fail-on-missing}
if [[ -n $mutation_tests ]]; then python3 -B "$here/rodata-closure-test.py" "$asm" "$work/tables.tsv" >&2; fi
