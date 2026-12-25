#!/usr/bin/env bash
# The pinned prover linked into an ELF for `check-linked-elf-prover-x64`: the pinned assembly
# (`Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`, `rustc_prover/build.sh` writes it) with a driver whose `main`
# calls `leanvm_prover_prove` and `leanvm_prover_execute`, as a position-independent executable over the C library.
# The assembler keeps every `SYM@GOTPCREL` load a GOT load (`-mrelax-relocations=no`), as the ingested code reads it.
# The file is not run: the check reads its bytes.
#
# Needs `clang` (or `CC`) with the C library's development files.
# Usage: formal/Proofs/lean_prover_asm/run/link-prover.sh OUT [LINKER ARGUMENT OR OBJECT]...
# ASM names another assembly file, for a test.
set -euo pipefail

[[ $# -ge 1 ]] || { echo "usage: $0 OUT [ARG]..." >&2; exit 2; }
out=$1
shift
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
asm=${ASM:-$here/../../../Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s}
[[ -f $asm ]] || { echo "link-prover.sh: no pinned assembly at $asm (run Bridge/rustc_prover/build.sh)" >&2; exit 1; }
cc=${CC:-clang}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat >"$tmp/driver.c" <<'EOF'
#include <stdint.h>
struct leanvm_prover_input;
struct leanvm_prover_output;
uint32_t leanvm_prover_prove(const struct leanvm_prover_input *, struct leanvm_prover_output *);
uint32_t leanvm_prover_execute(const struct leanvm_prover_input *, struct leanvm_prover_output *);
int main(int argc, char **argv) {
  (void)argv;
  /* Both entries are called; the arguments are never valid, as the file is not run. */
  if (argc > 1000) return (int)leanvm_prover_execute(0, 0);
  return (int)leanvm_prover_prove(0, 0);
}
EOF
"$cc" --target=x86_64-unknown-linux-gnu -Wa,-mrelax-relocations=no -c "$asm" -o "$tmp/prover.o"
"$cc" --target=x86_64-unknown-linux-gnu -O1 -c "$tmp/driver.c" -o "$tmp/driver.o"
"$cc" --target=x86_64-unknown-linux-gnu -pie -Wl,-z,relro,-z,now -o "$out" "$tmp/driver.o" "$tmp/prover.o" "$@" \
  -lpthread -lm -ldl
