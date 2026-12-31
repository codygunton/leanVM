#!/usr/bin/env bash
# Cuts the text of glibc's memory functions out of a library file (`gen.py`) and builds their proofs (`ProverGlibc`).
# `build.sh [--lib FILE]`; the default is the system's library on Debian. The file must be one of `libraries.txt`.
set -euo pipefail
cd "$(dirname "$0")/../.."
python3 -I scripts/glibc-mem/gen.py "$@"
lake build ProverGlibc
