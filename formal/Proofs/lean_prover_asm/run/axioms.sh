#!/usr/bin/env bash
# The axiom footprint of the package's declarations (`formal/tools/axiom-footprint.sh`), from a built package: the one
# list that `formal/check-all.sh`, `.github/workflows/prover-asm-proofs.yml` and `prover-asm-kernel.yml` check.
#
#   run/axioms.sh [--kernel] [RUN...]    RUN: x64, arm, witness, tier, models, pool, a model library
#                                        (ProverAsmModel<X>), or ProverAsmWitnessPlace; default: the first six
#
# - x64, arm: every declaration of the trees `NativeProver`, `NativeRustcProver{X64,Arm}` and `ProverAsm.Transcript`, of
#   the transcript's witnesses (`ProverAsm.Witness.{X64,Arm}` and `.Layout`), and of `Bridge`'s
#   `Bridge.NativeRustcProver{X64,Arm}` and `Bridge.ProverAsm`, the root theorems among them. Kraken's x86-64 and AArch64
#   modules cannot be loaded together: a run each. Not the tier's (`ProverAsm.Transcript.X64Tier`, the tier run's).
# - witness: every declaration of the other witnesses (`ProverAsm.Witness.*`): example states on which the premises of
#   the prover's theorems hold together. They import machine proofs whose walks the normal build evaluates natively.
# - tier: every declaration of the machine proofs of the x86v3clmul tier's transcript (`ProverAsm.Transcript.X64Tier.*`),
#   which close their walks' checks by `heavy_decide`. No module of the x64 run imports them.
# - models: every declaration of the models (`ProverAsm.Model.*`), of the runtime's lemmas (`ProverAsm.Runtime.*`) and
#   `heavy_decide`'s test.
# - pool: every declaration of the pool's trampolines' machine proofs (`ProverX64V3Clmul.Pool.*`) and of lane B's
#   machine proofs of `keccak_gkr::witness` (`ProverAsm.Witness.X64.*`, not the witness run's: see there).
# - ProverAsmModel<X>: every declaration of `ProverAsm.Model.<X>`, the libraries that a pull request's narrowed job
#   builds (`.github/scripts/affected.py`, `prover_asm_targets`); one run for all those given.
# - ProverAsmWitnessPlace: every declaration of the host that `scripts/place-gen.py` writes. The witness run has them too.
#
# Each depends on Lean's three standard axioms at most. In development mode (the default) `heavy_decide` is
# `native_decide` (`ProverAsm/Heavy.lean`), so the witness, tier, models and pool runs also allow its auxiliary axioms
# (`--allow-native`). The x64 and arm runs never do: the libraries of the transcript's proofs keep the kernel in both modes.
# `--kernel` reads the kernel-mode build (`formal/lake-build.py --kernel-checks`, `.lake/lakefile.kernel.toml`), where no
# run allows them. Every run is made; the script fails if one does.
set -euo pipefail
package=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
formal=$(cd "$package/../.." && pwd)
lake=(lake) native=(--allow-native)
if [ "${1:-}" = --kernel ]; then
  lake=(lake -f .lake/lakefile.kernel.toml) native=()
  shift
fi
[ $# -gt 0 ] || set -- x64 arm witness tier models pool
cd "$formal"
modules_in() { (cd "$1" && local skip=$2 && shift 2 && find "$@" -name '*.lean' | sed 's/\.lean$//; s,/,.,g' | grep -v "$skip" | sort | paste -sd ' ' -); }
# `footprint [--allow-native] PROJECT MODULES DECLARATION...`, in the package's workspace.
footprint() {
  (cd "$package" && "${lake[@]}" env bash "$formal/tools/axiom-footprint.sh" "$@")
}
status=0 libraries=() roots=()
for run in "$@"; do
  case $run in
    x64|arm)
      if [ "$run" = x64 ]; then
        arch=X64 other=Arm own=(ProverAsm/Transcript ProverAsm/Witness/X64.lean ProverAsm/Witness/Layout.lean)
        bridge=(Bridge/ProverAsm)
      else
        arch=Arm other=X64 own=(ProverAsm/Transcript ProverAsm/Witness/Arm.lean ProverAsm/Witness/Layout.lean)
        bridge=(Bridge/ProverAsm/Statement/Transcript)
      fi
      footprint Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm "$other\|^ProverAsm\.Transcript\.X64Tier\." NativeProver "NativeRustcProver$arch" "${own[@]}") $(modules_in . "$other" "Bridge/NativeRustcProver$arch" "${bridge[@]}")" \
        'NativeProver.*' "NativeRustcProver$arch.*" 'ProverAsm.Transcript.*' 'ProverAsm.Witness.*' \
        "Bridge.NativeRustcProver$arch.*" 'Bridge.ProverAsm.*' || status=1
      ;;
    witness)
      # Not `ProverAsm/Witness/X64/` (`BitNF`, `Lanes`, `Tramp`, `Transpose`): lane B's machine-code proofs of
      # `keccak_gkr::witness`, no witnesses of a statement. The `pool` run has them. (To be renamed under
      # `ProverX64V3Clmul.KeccakGkr.Witness`.)
      footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm '^ProverAsm\.Witness\.Arm$\|^ProverAsm\.Witness\.X64\.' ProverAsm/Witness)" \
        'ProverAsm.Witness.*' || status=1
      ;;
    tier)
      footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm NONE ProverAsm/Transcript/X64Tier)" \
        'ProverAsm.Transcript.X64Tier.*' || status=1
      ;;
    models)
      footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm NONE ProverAsm/Model ProverAsm/Runtime) ProverAsm.HeavyTest" \
        'ProverAsm.Model.*' 'ProverAsm.Runtime.*' \
        heavy_decide_sum heavy_decide_ne || status=1
      ;;
    pool)
      footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm NONE ProverX64V3Clmul/Pool ProverAsm/Witness/X64)" \
        'ProverX64V3Clmul.Pool.*' 'ProverAsm.Witness.X64.*' || status=1
      ;;
    ProverAsmWitnessPlace)
      footprint Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm NONE ProverAsm/Witness/Place)" 'ProverAsm.Witness.Place.*' || status=1
      ;;
    ProverAsmModel?*)
      libraries+=("ProverAsm/Model/${run#ProverAsmModel}")
      roots+=("ProverAsm.Model.${run#ProverAsmModel}.*")
      ;;
    *)
      echo "axioms.sh: unknown run '$run' (x64, arm, witness, tier, models, pool, ProverAsmWitnessPlace, ProverAsmModel<X>)" >&2
      exit 2
      ;;
  esac
done
if [ ${#libraries[@]} -gt 0 ]; then
  footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
    "$(modules_in Proofs/lean_prover_asm NONE "${libraries[@]}")" "${roots[@]}" || status=1
fi
exit "$status"
