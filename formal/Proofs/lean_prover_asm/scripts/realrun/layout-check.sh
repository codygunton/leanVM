#!/bin/sh
# layout-check.sh: the layout rows on the three shared records (plain, keccak, recursion). Exit 1 if a premise FAILS, 0 otherwise.
# Needs `realrun` and the modules Rows.Layout and Rows.LayoutOf built in this checkout (see REALRUN-LAYOUT.md, "gate command").
set -u
here=$(cd "$(dirname "$0")" && pwd)
: "${REALRUN_RECORDS:=$HOME/prover-fv/inputs/records}"; export REALRUN_RECORDS
python3 "$here/run.py" check --rows LayoutThreadsAt,LayoutStartTlsIn,LayoutOwnApart,LayoutPoolApart > "${1:-/dev/stdout}"
