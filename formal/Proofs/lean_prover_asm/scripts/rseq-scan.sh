#!/bin/sh
# No instruction of the pinned prover reaches a thread's rseq area.
#
# The kernel writes each thread's rseq area (glibc's `struct rseq`, at `__rseq_offset` = -352 from the thread
# pointer at the pin) by itself; the thread model has no step for it (`Design/X64.lean`, `Rseq`; `TCB-runtime.md`).
# The program could find that area only from the thread pointer or from glibc's `__rseq_offset`/`__rseq_size`. This
# scan fails if the pinned assembly
# - names `%fs` or `%gs`, or reads or writes their base (`rdfsbase`, `wrfsbase`, `rdgsbase`, `wrgsbase`): its
#   thread-locals it reaches through `__tls_get_addr` alone;
# - names `__rseq_offset` or `__rseq_size`;
# - calls `pthread_self`, the one library call that returns the thread pointer, anywhere but at the one site where
#   its result goes straight to `pthread_setname_np` as the thread to name (a worker's start, asm 406733: `callq
#   pthread_self`, `leaq -64(%rbp), %rsi`, `movq %rax, %rdi`, `callq pthread_setname_np`, with only `.loc` lines
#   between), or at a site of another shape.
# A text check of the assembly, not a proof: a pointer to the area that the program got in another way is not seen.
# RSEQ_SCAN_ASM names another assembly file (for a mutation test).
set -eu
asm=${RSEQ_SCAN_ASM:-$(dirname "$0")/../../../Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s}
[ -f "$asm" ] || { echo "rseq-scan: no $asm" >&2; exit 2; }
fail=0
hits=$(grep -nE '%[fg]s:|\b(rd|wr)[fg]sbase\b' "$asm" || true)
[ -z "$hits" ] || { printf 'rseq-scan: the pin reaches the thread pointer:\n%s\n' "$hits" >&2; fail=1; }
hits=$(grep -nE '__rseq_(offset|size)' "$asm" || true)
[ -z "$hits" ] || { printf 'rseq-scan: the pin names glibc rseq symbols:\n%s\n' "$hits" >&2; fail=1; }
# Each call of pthread_self: the next instructions (skipping .loc and labels) must be exactly the setname pattern.
bad=$(awk '
  /callq[ \t]+\*?pthread_self/ { n++; site = NR; want = 1; k = 0; next }
  want && /^[ \t]*\.loc|^[^ \t].*:$/ { next }
  want {
    k++; line = $0; gsub(/^[ \t]+|[ \t]+$/, "", line); gsub(/[ \t]+/, " ", line)
    if (k == 1 && line != "leaq -64(%rbp), %rsi") { print site; want = 0 }
    else if (k == 2 && line != "movq %rax, %rdi") { print site; want = 0 }
    else if (k == 3) { if (line !~ /^callq \*?pthread_setname_np/) print site; want = 0 }
  }
  END { if (n != 1) print "count " n }' "$asm")
[ -z "$bad" ] || { printf 'rseq-scan: pthread_self sites not of the known shape (one site, its result to pthread_setname_np):\n%s\n' "$bad" >&2; fail=1; }
[ "$fail" = 0 ] || exit 1
echo "rseq-scan: no %fs/%gs operand or base access, no __rseq_offset/__rseq_size, one pthread_self site, its result to pthread_setname_np, in $(basename "$asm")"
