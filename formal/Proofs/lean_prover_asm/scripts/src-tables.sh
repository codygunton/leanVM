#!/usr/bin/env bash
# Regenerate the transpose's committed source tables, ProverAsm/Witness/X64/Lanes/WalksTabs.lean and
# ProverAsm/Witness/X64/BlockLanes/LanesWalksTabs.lean, from the walks' leaves
# (cli/GenerateSrcTables.lean); with --check, compare them with the committed ones instead.
# The tables are data trusted for nothing: the walks' modules check each against its leaf.
# Usage, from anywhere: scripts/src-tables.sh [--check]
set -euo pipefail

case ${1:-} in
  "" | --check) ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

pkg=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$pkg"
lake build -q ProverAsm.Witness.X64.Lanes.WalksDefs ProverAsm.Witness.X64.BlockLanes.LanesWalksDefs
lake env lean --run cli/GenerateSrcTables.lean "$pkg" ${1:+"$1"}
