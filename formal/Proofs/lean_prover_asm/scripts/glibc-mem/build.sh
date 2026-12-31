#!/usr/bin/env bash
# Cuts the text of glibc's memory functions out of a library file (`gen.py`), builds their proofs (`ProverGlibc`), and checks with Kraken's decoder that the text is the file's bytes (`check.lean`).
# `build.sh [FILE]`; the default is the system's library on Debian. The file must be one of `libraries.txt`.
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=${1:-/lib/x86_64-linux-gnu/libc.so.6}
python3 -I scripts/glibc-mem/gen.py --lib "$lib"
lake build ProverGlibc Bridge.Elf.Binary.DecodeX64
lake env lean --run scripts/glibc-mem/check.lean "$lib"
