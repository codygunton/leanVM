#!/usr/bin/env bash
# Generates P.03 for the linked test file from its recording, and the P.02 certificate under it, and builds both: `scripts/p03record/build.sh [--generate-only] [ELF [RECORD]]`.
# It starts no process of the prover. ELF defaults to $HOME/prover-fv/inputs/p02/wave0.elf, RECORD to $HOME/prover-fv/inputs/records/p03; both generators refuse any other file or record by its sha256.
# The generated modules (ProverAsm/P02Cert/, ProverAsm/P03Rec/) are not in Git and not a default target.
set -euo pipefail
GEN_ONLY=0
if [ "${1:-}" = --generate-only ]; then GEN_ONLY=1; shift; fi
ELF=${1:-$HOME/prover-fv/inputs/p02/wave0.elf} RECORD=${2:-$HOME/prover-fv/inputs/records/p03}
cd "$(dirname "$0")/../.."
export PATH=$HOME/.elan/bin:$PATH
scripts/p02cert/build.sh --generate-only "$ELF"
python3 scripts/p03record/generate.py --elf "$ELF" --record "$RECORD"
if [ "$GEN_ONLY" = 0 ]; then lake build ProverAsmP03; fi
