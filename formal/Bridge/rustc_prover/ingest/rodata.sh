#!/usr/bin/env bash
# The read-only data the prover's entry points read (`rodata-closure.py`) against the Lean table lists: the report of the
# pinned assembly (`../build.sh` writes it) on standard output, and with `--check` a failure when a contract
# `rodata-contracts.json` marks `clean` has a label its closure reads missing from its lists or an alignment mismatch.
# The tables' alignments and bytes are the Lean values `dump-tables` prints (`Proofs/lean_prover_asm/cli/DumpTables.lean`,
# `lake build dump-tables` in the package first, or `DUMP_TABLES=path`); `--check` also fails when a table's bytes or size
# differ from the assembly's data under its label, when a label of a Lean list has no contract entry, and when
# `constants-lean.py`'s Lean file is stale; it needs the executable. The jump tables the proofs state are
# `cli/DumpJumpTables.lean`'s (`lake env lean --run`, in the package, after building its `roots`), joined to the dump:
# `--check` fails when one differs from the assembly's entries in order. The lists the proofs state outside the
# statement (`runRoData`, `placeValueTables`) are `cli/DumpProofTables.lean`'s, joined the same way. `--check` also
# fails when an alignment `tableAlign` lists does not follow from the assembly's sections, `.p2align`s and data, and when
# an instruction needs more than `tableAlign` gives a label it lists or a label of `constants`. A failing program fails
# the script (`set -e`). Every jump table of the image's list `proverRelro` is compared with the assembly too, and
# `--check` fails when no proof states one's targets and `unstated_jump_tables` does not list it with its owner.
# Usage, from anywhere: ingest/rodata.sh [--check]
set -euo pipefail

case ${1:-} in
  "" | --check) ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
asm=$here/../shim/asm/prover-x86v3clmul.s
[[ -f $asm ]] || { echo "rodata.sh: no pinned assembly at $asm (run ../build.sh)" >&2; exit 1; }
dump=${DUMP_TABLES:-$here/../../../Proofs/lean_prover_asm/.lake/build/bin/dump-tables}
tables=()
if [[ -x $dump ]]; then
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  "$dump" > "$work/tables.tsv"
  (cd "$here/../../../Proofs/lean_prover_asm" && lake env lean --run cli/DumpProofTables.lean) >> "$work/tables.tsv"
  (cd "$here/../../../Proofs/lean_prover_asm" && lake env lean --run cli/DumpJumpTables.lean) >> "$work/tables.tsv"
  tables=(--tables "$work/tables.tsv")
elif [[ -n ${1:-} ]]; then
  echo "rodata.sh: no dump-tables executable at $dump (lake build dump-tables in Proofs/lean_prover_asm)" >&2
  exit 1
fi
python3 -B "$here/rodata-closure.py" "$asm" --check "$here/rodata-contracts.json" "${tables[@]}" ${1:+--fail-on-missing}
[[ -z ${1:-} ]] || python3 -B "$here/constants-lean.py" --check
