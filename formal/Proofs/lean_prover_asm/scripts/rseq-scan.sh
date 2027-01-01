#!/bin/sh
# No instruction of the pinned prover reaches a thread's rseq area by its thread pointer.
#
# The kernel writes each thread's rseq area (glibc's `struct rseq`, at `__rseq_offset` = -352 from the thread
# pointer at the pin) by itself; the thread model has no step for it (`Design/X64.lean`, `Rseq`; `TCB-runtime.md`).
# The program could name that area only through the thread pointer: a `%fs`/`%gs` operand, or `rdfsbase`/`rdgsbase`.
# Its thread-locals it reaches through `__tls_get_addr` alone. This scan fails if the pinned assembly has any of them.
# Text check of the assembly, not a proof: a pointer to the area obtained otherwise (none of the library's calls
# that the program makes returns one) is not seen.
set -eu
asm=$(dirname "$0")/../../../Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s
[ -f "$asm" ] || { echo "rseq-scan: no $asm" >&2; exit 2; }
hits=$(grep -nE '%[fg]s:|\b(rd|wr)[fg]sbase\b' "$asm" || true)
if [ -n "$hits" ]; then
  printf 'rseq-scan: the pin reaches the thread pointer:\n%s\n' "$hits" >&2
  exit 1
fi
echo "rseq-scan: no %fs/%gs operand and no rd/wrfsbase, rd/wrgsbase in $(basename "$asm")"
