#!/usr/bin/env bash
# The linked-ELF check of the prover pin on real images: the pin as `link-prover.sh` links it, which must be accepted,
# and links that break one condition each, which must be refused for that reason.
#
# Every image is a real link of the pinned assembly (one of them with a line added to it), but for two copies of the first
# with one byte of a read-only table changed.
# If the first image is refused, the script stops: no other case means anything then.
#
# Usage: formal/Proofs/lean_prover_asm/run/linked-image-regressions.sh BIN [WORK]
#   BIN: the directory with `check-linked-elf-prover-x64` and `got-evidence-prover-x64` (`.lake/build/bin`).
#   WORK: a directory for the images and the outputs, which stay there (default: a new temporary directory).
set -euo pipefail

[[ $# -ge 1 && $# -le 2 ]] || { echo "usage: $0 BIN [WORK]" >&2; exit 2; }
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
bin=$(cd "$1" && pwd)
work=${2:-$(mktemp -d)}
mkdir -p "$work"
pin=$here/../../../Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s
sums=$here/../../../Bridge/rustc_prover/SHA256SUMS
cc=${CC:-clang}
key=_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS

want=$(awk '$2 == "shim/asm/prover-x86v3clmul.s" { print $1 }' "$sums")
[[ -n $want && $(sha256sum "$pin" | cut -d' ' -f1) == "$want" ]] || { echo "the assembly is not the pinned one" >&2; exit 1; }
echo "ASSEMBLY $want"
"$cc" --version | head -1
ld --version | head -1
sha256sum "$bin/check-linked-elf-prover-x64" "$bin/got-evidence-prover-x64"

# run TOOL IMAGE: the tool's exit code, its output in WORK/IMAGE.TOOL.txt.
run() {
  local t0=$SECONDS rc=0
  "$bin/$1" "$work/$2.elf" >"$work/$2.$1.txt" 2>&1 || rc=$?
  echo "RAN $2 $1 exit $rc in $((SECONDS - t0)) s" >&2
  echo "$rc"
}
fails=0
# refused IMAGE TOOL TEXT: the tool exits 1 and says TEXT.
refused() {
  if [[ $(run "$2" "$1") -eq 1 ]] && grep -qF -- "$3" "$work/$1.$2.txt"; then echo "PASS $1: refused by $2, \"$3\""
  else echo "FAIL $1: $2 did not refuse it with \"$3\":"; tail -5 "$work/$1.$2.txt" | cut -c1-600; fails=$((fails + 1)); fi
}

"$here/link-prover.sh" "$work/real.elf"
sha256sum "$work/real.elf"
readelf -lW "$work/real.elf" | grep -E 'Elf file type|LOAD|TLS|RELRO|DYNAMIC'
c=$(run check-linked-elf-prover-x64 real)
g=$(run got-evidence-prover-x64 real)
cut -c1-600 "$work/real.check-linked-elf-prover-x64.txt" | tail -12
grep -E '^(CHECK|TOTAL|LOADER|UNFOUND|UNWALKED|CONFLICT)' "$work/real.got-evidence-prover-x64.txt" | cut -c1-300 || true
if [[ $c -ne 0 || $g -ne 0 ]]; then
  echo "NOT ACCEPTED: the real image is refused (check $c, slots $g); no other case is run"
  exit 1
fi
echo "PASS real: accepted"

# One byte of a read-only table changed in a copy: of one that only AVX instructions read, and of one that no ingested
# function reads, which the checker finds by its bytes.
python3 - "$pin" "$work" real.elf avxbyte.elf .LCPI615_0 unreadbyte.elf .LCPI114_0 <<'EOF'
import struct, sys
pin, work, real, *cases = sys.argv[1:]
lines = [l.strip().split() for l in open(pin)]
image = open(f'{work}/{real}', 'rb').read()
sizes = {'.byte': 'B', '.quad': 'q'}
for name, label in zip(cases[::2], cases[1::2]):
    i = lines.index([label + ':']) + 1
    table = b''
    while lines[i] and lines[i][0] in sizes:
        table += struct.pack('<' + sizes[lines[i][0]], int(lines[i][1]))
        i += 1
    at = [o for o in range(0, len(image), 16) if image.startswith(table, o)]
    if len(table) < 16 or len(at) != 1:
        sys.exit(f'{label}: {len(table)} bytes at {len(at)} places of the image, not one')
    changed = bytearray(image)
    changed[at[0] + 3] ^= 1
    open(f'{work}/{name}', 'wb').write(changed)
    print(f'CHANGED {name}: byte 3 of {label}, file offset {at[0] + 3:#x}')
EOF
refused avxbyte check-linked-elf-prover-x64 "rodata table \`.LCPI615_0\`"
refused avxbyte check-linked-elf-prover-x64 "its bytes are not at its address"
refused unreadbyte check-linked-elf-prover-x64 "could not locate x86-64 rodata section \`.LCPI114_0\`"

# The image linked at 0x10000: its first PT_LOAD, with the ELF header, is not at the address 0.
"$here/link-prover.sh" "$work/base.elf" -Wl,-Ttext-segment=0x10000
refused base check-linked-elf-prover-x64 "does not map the file's ELF header at the address 0"

# The key of the thread-local destructors' guard one byte past a multiple of 8.
python3 - "$pin" "$work/misaligned.s" "$key" <<'EOF'
import sys
src, dst, key = sys.argv[1:]
lines = open(src).read().split('\n')
at = [i for i, l in enumerate(lines) if l == key + ':']
if len(at) != 1 or not lines[at[0] - 1].startswith('\t.p2align\t3'):
    sys.exit('the key is not one label after `.p2align 3`')
lines.insert(at[0], '\t.byte\t0')
open(dst, 'w').write('\n'.join(lines))
EOF
ASM=$work/misaligned.s "$here/link-prover.sh" "$work/misaligned.elf"
refused misaligned check-linked-elf-prover-x64 "static \`$key\`"
refused misaligned check-linked-elf-prover-x64 "is not 8-byte aligned"

# `open64` defined in the program itself: the loader fills no slot for it.
echo 'int open64(const char *p, int f, ...) { (void)p; (void)f; return -1; }' >"$work/open64.c"
"$cc" --target=x86_64-unknown-linux-gnu -O1 -c "$work/open64.c" -o "$work/open64.o"
"$here/link-prover.sh" "$work/open64.elf" "$work/open64.o"
refused open64 got-evidence-prover-x64 "no GLOB_DAT or JUMP_SLOT relocation names \`open64\`"

# Lazy binding: the slots are not filled before the program runs.
"$here/link-prover.sh" "$work/lazy.elf" -Wl,-z,lazy
refused lazy check-linked-elf-prover-x64 "immediate binding"

# No RELRO: the slots stay writable.
"$here/link-prover.sh" "$work/norelro.elf" -Wl,-z,norelro
refused norelro check-linked-elf-prover-x64 "RELRO"

echo "IMAGES in $work"
[[ $fails -eq 0 ]] || { echo "$fails cases failed" >&2; exit 1; }
echo "ALL PASSED"
