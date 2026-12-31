#!/usr/bin/env bash
# Generates the P.02 certificate from the linked test file and builds it: `scripts/p02cert/build.sh [ELF]`.
# ELF defaults to $HOME/prover-fv/inputs/p02/wave0.elf; gen.py refuses any file whose sha256 is not the pinned one.
# The generated library (ProverAsm/P02Cert/) is not in Git and not a default target.
set -euo pipefail
ELF=${1:-$HOME/prover-fv/inputs/p02/wave0.elf}
cd "$(dirname "$0")/../.."
export PATH=$HOME/.elan/bin:$PATH
# what the generator's two Lean programs import
lake build ProverAsm.Contract.Prove.ImageListsAll ProverX64V3Clmul.Execute.ExecOnce.ImageFrom ProverAsm.Runtime.X64.LinkedChecks \
  ProverAsm.P02CertSrc.RawLists ProverAsm.P02CertSrc.TargetImage ProverAsm.P02CertSrc.Coverage ProverAsm.P02CertSrc.PlacesApart ProverAsm.P02CertSrc.ParseFast
python3 -I scripts/p02cert/gen.py --elf "$ELF"
lake build ProverAsmP02Cert
