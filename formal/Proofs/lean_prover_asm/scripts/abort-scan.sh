#!/bin/sh
# The pinned prover calls C `abort` from one place: std's `abort_internal`.
#
# The thread model counts a thread at `abort` as an end of the process when the call came from the C library's
# places `lib` (`FatalStop lib`, `ProcAbort` in `Design/X64.lean`), and Rust's own abort, after a panic, as no end
# (`PanicStop`). Open there: `lib` must not hold a place of the program; it comes from `Host.lib`. Until then this
# scan pins down the one place of the program it must not hold: it fails unless the pinned assembly names `abort`
# at exactly one line, asm 402869, `callq *abort@GOTPCREL(%rip)` in std's `abort_internal` (the return address
# `.Ltmp24692`), with no other reference (a call or jump, a GOT or PLT slot, a data word, a `.set`).
# A text check of the assembly, not a proof. ABORT_SCAN_ASM names another assembly file (for a mutation test).
set -eu
asm=${ABORT_SCAN_ASM:-$(dirname "$0")/../../../Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s}
[ -f "$asm" ] || { echo "abort-scan: no $asm" >&2; exit 2; }
# `abort` as a whole symbol, with or without a relocation suffix (`@GOTPCREL`, `@PLT`, ...); not `abort_internal`,
# not a mangled name (`5abort`), not text in a string.
hits=$(grep -nE '(^|[^A-Za-z0-9_.$"])abort($|[^A-Za-z0-9_$"])' "$asm" | grep -vE '^[0-9]+:[[:space:]]*\.(asciz|ascii|string)[[:space:]]' || true)
want='402869:	callq	*abort@GOTPCREL(%rip)'
[ "$hits" = "$want" ] || { printf 'abort-scan: the references to abort are not the one call at 402869:\n%s\n' "$hits" >&2; exit 1; }
prev=$(sed -n '402858p' "$asm")
[ "$prev" = '_RNvNtNtNtCs8ZKwes1zzDd_3std3sys3pal4unix14abort_internal:' ] ||
  { echo "abort-scan: line 402858 is not abort_internal's label: $prev" >&2; exit 1; }
next=$(sed -n '402870p' "$asm")
[ "$next" = '.Ltmp24692:' ] || { echo "abort-scan: line 402870 is not .Ltmp24692: $next" >&2; exit 1; }
echo "abort-scan: one reference to abort, asm 402869 in abort_internal (return address .Ltmp24692), in $(basename "$asm")"
