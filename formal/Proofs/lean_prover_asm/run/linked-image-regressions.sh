#!/usr/bin/env bash
# The linked-ELF check of the prover pin on real images: the pin as `link-prover.sh` links it, which must be accepted,
# and links that break one condition each, which must be refused for that reason.
#
# Every image is a real link of the pinned assembly (one of them with a line added to it), but for eight copies of
# the first: three with one byte of a read-only table changed, one with the loader's word of a relocated table changed, four
# with the loader's word of a static or its symbol changed.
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
run=${key%5DTORS}3run
dso=_rust_extern_with_linkage_68c81ae915296b05___dso_handle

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

# One byte of a read-only table changed in a copy: of one that only AVX instructions read, and of one that only
# `memchr_aligned` reads.
python3 - "$pin" "$work" real.elf avxbyte.elf .LCPI615_0 memchrbyte.elf .LCPI114_0 <<'EOF'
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
refused memchrbyte check-linked-elf-prover-x64 "rodata table \`.LCPI114_0\`"
refused memchrbyte check-linked-elf-prover-x64 "its bytes are not at its address"

# The sizes of the opening's rounds, which a relocated table names by an assembler local with two of its words: one byte of
# them changed, and one of the two words moved to the bytes after them.
python3 - "$pin" "$work" .Lanon.94652743c5a109e45c8ff487e7f2c5e1.160 <<'EOF'
import struct, sys
pin, work, label = sys.argv[1:]
lines = [l.strip().split(None, 1) for l in open(pin)]
i = lines.index([label + ':']) + 1
data = b''
while lines[i] and lines[i][0] in ('.asciz', '.ascii'):
    data += eval('b' + lines[i][1]) + (b'\0' if lines[i][0] == '.asciz' else b'')
    i += 1
image = open(f'{work}/real.elf', 'rb').read()
if len(data) < 24 or image.count(data) != 1:
    sys.exit(f'{label}: {len(data)} bytes, {image.count(data)} times in the image')
at = image.index(data)
phoff, = struct.unpack_from('<Q', image, 32)
size, count = struct.unpack_from('<HH', image, 54)
loads = [struct.unpack_from('<IIQQQQ', image, phoff + size * k) for k in range(count)]
[address] = [at - offset + vaddr for kind, _, offset, vaddr, _, filesz in loads
             if kind == 1 and offset <= at < offset + filesz]
relocation = struct.pack('<Qq', 8, address)
if image.count(relocation) != 2:
    sys.exit(f'{label}: {image.count(relocation)} relocations to it, not two')
copy = bytearray(image)
copy[at] ^= 1
open(f'{work}/roundbyte.elf', 'wb').write(copy)
copy = bytearray(image)
struct.pack_into('<q', copy, image.rindex(relocation) + 8, address + len(data))
open(f'{work}/roundword.elf', 'wb').write(copy)
print(f'CHANGED roundbyte, roundword: {label} at {address:#x}')
EOF
refused roundbyte check-linked-elf-prover-x64 "rodata table \`.Lanon.94652743c5a109e45c8ff487e7f2c5e1.160\`"
refused roundword check-linked-elf-prover-x64 "expected \`.Lanon.94652743c5a109e45c8ff487e7f2c5e1.160\` at"

# The two words of statics that name a symbol the checker does not place (`proverStaticExtWords`): each word changed, and the
# symbol of `.symtab` of another type, or in another segment with the word moved along.
python3 - "$work" "$key" "$dso" <<'EOF'
import struct, sys
work, key, dso = sys.argv[1:]
image = open(f'{work}/real.elf', 'rb').read()
run, handle, other = key[:-len('5DTORS')] + '3run', '__dso_handle', 'leanvm_prover_prove'
shoff, = struct.unpack_from('<Q', image, 40)
size, count = struct.unpack_from('<HH', image, 58)
sections = [struct.unpack_from('<IIQQQQIIQQ', image, shoff + size * i) for i in range(count)]
[(_, _, _, _, at, length, link, _, _, _)] = [t for t in sections if t[1] == 2]
names = sections[link][4]
symbols = {}
for o in range(at, at + length, 24):
    start = names + struct.unpack_from('<I', image, o)[0]
    symbols.setdefault(image[start:image.index(b'\0', start)].decode(), []).append(o)
def entry(name):
    [o] = symbols[name]
    return o
def address(name):
    return struct.unpack_from('<Q', image, entry(name) + 8)[0]
def relocation(word, target):
    return struct.pack('<QQq', word, 8, target)
def write(name, word, old, new, change=lambda copy: None):
    if image.count(relocation(word, old)) != 1:
        sys.exit(f'{name}: not one relocation of the word at {word:#x} to {old:#x}')
    copy = bytearray(image.replace(relocation(word, old), relocation(word, new)))
    change(copy)
    if copy == image:
        sys.exit(f'{name}: nothing changed')
    open(f'{work}/{name}.elf', 'wb').write(copy)
    print(f'CHANGED {name}: the word at {word:#x}, {old:#x} to {new:#x}')
def as_object(copy):
    copy[entry(run) + 4] = copy[entry(run) + 4] & 0xF0 | 1
def in_data(copy):
    struct.pack_into('<Q', copy, entry(run) + 8, address(handle))
write('handleword', address(dso), address(handle), address(handle) + 8)
write('dtorsword', address(key) + 8, address(run), address(other))
write('dtorstype', address(key) + 8, address(run), address(run), as_object)
write('dtorssegment', address(key) + 8, address(run), address(handle), in_data)
EOF
refused handleword check-linked-elf-prover-x64 "not \`__dso_handle\` at"
refused dtorsword check-linked-elf-prover-x64 "not \`$run\` at"
refused dtorstype check-linked-elf-prover-x64 "\`$run\` has the symbol type 1"
refused dtorssegment check-linked-elf-prover-x64 "is not in a PT_LOAD segment with the flags 5"

# A second symbol with the name of the guard's destructor.
printf '\t.text\n%s:\n\tretq\n' "$run" >"$work/twice.s"
"$cc" --target=x86_64-unknown-linux-gnu -c "$work/twice.s" -o "$work/twice.o"
"$here/link-prover.sh" "$work/twice.elf" "$work/twice.o"
refused twice check-linked-elf-prover-x64 "\`$run\` has 2 entries in .symtab"

# The image linked at 0x10000: its first PT_LOAD, with the ELF header, is not at the address 0.
"$here/link-prover.sh" "$work/base.elf" -Wl,-Ttext-segment=0x10000
refused base check-linked-elf-prover-x64 "does not map the file's ELF header at the address 0"

# The read-only data moved up, so that relocated tables lie across 2^31: a relative word may not reach its target.
"$here/link-prover.sh" "$work/high.elf" -Wl,--section-start=.rodata=0x7ffd3000
refused high check-linked-elf-prover-x64 "it must end below 2^31, for the relative words"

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
