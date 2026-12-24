#!/usr/bin/env bash
# Regression cases of the prover's linked-ELF external checks on real images (held, DecoderExt3).
#
# Links the pinned prover (`link-prover.sh`), runs the compiled harnesses `ext-edges-prover-x64` and
# `got-evidence-prover-x64` on it (each check must pass), then writes patched copies of that link, one
# fault each, and asserts that the harnesses reject each copy with the named failure. The patch sites
# come from the harnesses' output on the unpatched link, so the cases follow any relink or layout
# change. Every patch prints its file offset, old and new bytes; every image prints its sha256. The
# images stay in WORK; nothing this script writes is committed.
#
# Usage: formal/Proofs/lean_prover_asm/run/linked-ext-regressions.sh BIN [WORK]
#   BIN: the directory with the two harnesses (`.lake/build/bin` or `.lake/build-dev/bin`).
#   WORK: a directory for the link and the copies (default: a new temporary directory).
set -euo pipefail

[[ $# -ge 1 && $# -le 2 ]] || { echo "usage: $0 BIN [WORK]" >&2; exit 2; }
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
bin=$1
work=${2:-$(mktemp -d)}
mkdir -p "$work"
ext=$bin/ext-edges-prover-x64
got=$bin/got-evidence-prover-x64
fails=0
check() { if "$@"; then echo "PASS $case"; else echo "FAIL $case"; fails=$((fails + 1)); fi; }

bash "$here/link-prover.sh" "$work/prover.elf"
sha256sum "$work/prover.elf"
case=positive
"$ext" "$work/prover.elf" > "$work/pos-ext.txt" && ext_rc=0 || ext_rc=$?
"$got" "$work/prover.elf" > "$work/pos-got.txt" && got_rc=0 || got_rc=$?
grep '^TOTAL\|^PLTSTUB\|^CHECK\|^LOADER' "$work/pos-ext.txt" "$work/pos-got.txt"
check test "$ext_rc" -eq 0 -a "$got_rc" -eq 0
[[ $fails -eq 0 ]] || { echo "the unpatched link fails; no regression case is meaningful" >&2; exit 1; }

# The patches. Each writes WORK/NAME.elf and a line `EXPECT NAME TOOL PATTERN` to WORK/expect.txt: TOOL `ext`
# or `got` (the harness must exit non-zero and print PATTERN), or `loader` (`got-evidence-prover-x64` must print
# PATTERN, its `x64LoaderSlot` line).
python3 - "$work" <<'EOF'
import re, struct, sys
work = sys.argv[1]
elf = open(f'{work}/prover.elf', 'rb').read()
ext = open(f'{work}/pos-ext.txt').read().splitlines()
got = open(f'{work}/pos-got.txt').read().splitlines()
expect = open(f'{work}/expect.txt', 'w')

e_phoff, = struct.unpack_from('<Q', elf, 0x20)
phnum, = struct.unpack_from('<H', elf, 0x38)
segs = []
for i in range(phnum):
    pt, fl, off, va, pa, fs, ms = struct.unpack_from('<IIQQQQQ', elf, e_phoff + 56 * i)
    if pt == 1:
        segs.append((va, off, fs))
def foff(va):
    for v, o, fs in segs:
        if v <= va < v + fs:
            return o + va - v
    raise SystemExit(f'no file offset for {va:#x}')
shoff, = struct.unpack_from('<Q', elf, 0x28)
shnum, = struct.unpack_from('<H', elf, 0x3c)
sh = [struct.unpack_from('<IIQQQQIIQQ', elf, shoff + 64 * i) for i in range(shnum)]

def write(name, patches, tool, pattern):
    b = bytearray(elf)
    for off, new in patches:
        print(f'PATCH {name} file offset {off:#x}: {elf[off:off + len(new)].hex()} -> {new.hex()}')
        b[off:off + len(new)] = new
    open(f'{work}/{name}.elf', 'wb').write(b)
    expect.write(f'EXPECT\t{name}\t{tool}\t{pattern}\n')

def edges(cls):
    return [l.split('\t') for l in ext if l.startswith(f'EDGE\t{cls}\t')]
def label_of(e):
    return e[4].strip('[]')

# neg-target: the first direct call or jump (E8/E9 rel32) to a defined symbol reaches 16 bytes further.
e = next(e for e in edges('direct') if elf[foff(int(e[2], 16))] in (0xe8, 0xe9))
pc = int(e[2], 16); o = foff(pc)
rel, = struct.unpack_from('<i', elf, o + 1)
write('neg-target', [(o + 1, struct.pack('<i', rel + 16))], 'ext',
      f'^FAIL\t{pc:#x}\t.*reaches {pc + 5 + rel + 16:#x}, but its external target is at {pc + 5 + rel:#x}')
target_label = label_of(e)

# .symtab entries
symtab = next(s for s in sh if s[1] == 2)
strtab = sh[symtab[6]]
syms = []
for i in range(symtab[5] // 24):
    so = symtab[4] + 24 * i
    nm, info, other, shndx, value, size = struct.unpack_from('<IBBHQQ', elf, so)
    p = strtab[4] + nm
    syms.append((so, nm, info, shndx, value, elf[p:elf.index(b'\0', p)].decode('latin1')))
def nedges(label):
    return sum(1 for x in edges('direct') if label_of(x) == label)

# neg-missing: the .symtab name of that target loses its second character.
ents = [s for s in syms if s[5] == target_label]
p = strtab[4] + ents[0][1] + 1
write('neg-missing', [(p, bytes([ord('X') if elf[p] != ord('X') else ord('Y')]))], 'ext',
      f'COUNT {nedges(target_label)} names a label that .symtab does not define at one address')

# neg-ambiguous: a second external target's .symtab entry takes the first target's name, so the first
# is defined at two addresses and the second at none.
other_label = next(label_of(x) for x in edges('direct') if label_of(x) != target_label)
oth = next(s for s in syms if s[5] == other_label)
write('neg-ambiguous', [(oth[0], struct.pack('<I', ents[0][1]))], 'ext',
      f'COUNT {nedges(target_label) + nedges(other_label)} names a label that .symtab does not define at one address')

# neg-lea: the first checked lea (a named function pointer) computes 16 bytes further.
lea = next(l.split('\t') for l in ext if l.startswith('LEA\t'))
pc = int(lea[1], 16); o = foff(pc)
d = o + 3 if elf[o] in (0x48, 0x4c) and elf[o + 1] == 0x8d else o + 2
assert elf[d - 2] == 0x8d and elf[d - 1] & 0xc7 == 0x05, elf[o:o + 7].hex()
disp, = struct.unpack_from('<i', elf, d)
write('neg-lea', [(d, struct.pack('<i', disp + 16))], 'ext', f'^FAIL\t{pc:#x}\t.*the lea at {pc:#x} computes')

# The PLT stub and the loader slots.
stub, slot = (int(x, 16) for x in re.search(r'^PLTSTUB \S+ (0x[0-9a-f]+) slot \(some (0x[0-9a-f]+)\)',
                                             '\n'.join(ext), re.M).groups())
loader = {l.split('\t')[1]: l.split('\t')[2] for l in got if l.startswith('LOADER\t')}
tls_slot = int(re.search(r'0x[0-9a-f]+', loader['__tls_get_addr']).group(), 16)
other_stub = stub - 0x10

# neg-plt-call: the first _Unwind_Resume@PLT call reaches the stub before it.
e = edges('plt')[0]
pc = int(e[2], 16); o = foff(pc)
assert elf[o] == 0xe8
write('neg-plt-call', [(o + 1, struct.pack('<i', other_stub - (pc + 5)))], 'ext',
      f'^FAIL\t{pc:#x}\t.*does not reach its checked PLT stub')
# neg-plt-slot: the stub jumps through __tls_get_addr's slot.
so = foff(stub)
assert elf[so:so + 2] == b'\xff\x25' and stub + 6 + struct.unpack_from('<i', elf, so + 2)[0] == slot
write('neg-plt-slot', [(so + 2, struct.pack('<i', tls_slot - (stub + 6)))], 'ext',
      '^PLTSTUB FAIL no jmp \\*disp32\\(%rip\\) in an executable segment reads the GOT slot of `_Unwind_Resume`')
# neg-plt-stub: the stub is FF 15 (call *disp32(%rip)), not a jump.
write('neg-plt-stub', [(so + 1, b'\x15')], 'ext',
      '^PLTSTUB FAIL no jmp \\*disp32\\(%rip\\) in an executable segment reads the GOT slot of `_Unwind_Resume`')

# Dynamic relocations and entries.
relas = []
for s in sh:
    if s[1] == 4:
        for i in range(s[5] // 24):
            ro = s[4] + 24 * i
            off, info, add = struct.unpack_from('<QQq', elf, ro)
            relas.append((ro, off, info))
slots = {l.split('\t')[1]: int(l.split('\t')[2], 16) for l in got if l.startswith('SLOT\t')}
def rela_at(va):
    return next(r for r in relas if r[1] == va)
# neg-got: memcpy's relocation names memmove.
mc, mm = rela_at(slots['memcpy']), rela_at(slots['memmove'])
write('neg-got', [(mc[0] + 8, struct.pack('<Q', (mm[2] >> 32) << 32 | (mc[2] & 0xffffffff)))], 'got',
      '^CHECK FAIL no GLOB_DAT or JUMP_SLOT relocation names `memcpy`')
# neg-lazy: no immediate binding (DT_FLAGS BIND_NOW, DT_FLAGS_1 NOW, DT_BIND_NOW cleared).
dyn = next(s for s in sh if s[1] == 6)
pl = []
for i in range(dyn[5] // 16):
    do = dyn[4] + 16 * i
    tag, val = struct.unpack_from('<qQ', elf, do)
    if tag == 30: pl.append((do + 8, struct.pack('<Q', val & ~8)))
    if tag == 0x6ffffffb: pl.append((do + 8, struct.pack('<Q', val & ~1)))
    if tag == 24: pl.append((do, struct.pack('<q', 0x6ffffdff)))
write('neg-lazy', pl, 'got', '^CHECK FAIL the file does not ask for immediate binding')
# neg-abort: abort's GLOB_DAT relocation becomes R_X86_64_NONE.
ab = rela_at(int(re.search(r'0x[0-9a-f]+', loader['abort']).group(), 16))
write('neg-abort', [(ab[0] + 8, struct.pack('<Q', ab[2] & ~0xffffffff))], 'loader', '^LOADER\tabort\tnone\t')
EOF

while IFS=$'\t' read -r _ name tool pattern; do
  case=$name
  sha256sum "$work/$name.elf"
  if [[ $tool == ext ]]; then "$ext" "$work/$name.elf" > "$work/$name.txt" && rc=0 || rc=$?
  else "$got" "$work/$name.elf" > "$work/$name.txt" && rc=0 || rc=$?; fi
  if [[ $pattern == COUNT\ * ]]; then
    want=${pattern#COUNT }; n=${want%% *}; msg=${want#* }
    have=$(grep -c "^FAIL.*$msg" "$work/$name.txt" || true)
    echo "  $name: $have FAIL lines '$msg' (expected $n), exit $rc"
    check test "$rc" -ne 0 -a "$have" -eq "$n" -a "$(grep -c '^FAIL' "$work/$name.txt")" -eq "$n"
  else
    grep -P "$pattern" "$work/$name.txt" | head -1 | cut -c1-240 | sed 's/^/  /' || true
    # A loader slot that `x64LoaderSlot` rejects is not one of the checked GOT slots, so only the line counts.
    [[ $tool == loader ]] && rc=1
    check test "$rc" -ne 0 -a -n "$(grep -P "$pattern" "$work/$name.txt" || true)"
  fi
done < "$work/expect.txt"

echo "linked-ext-regressions: $fails failed (images in $work)"
[[ $fails -eq 0 ]]
