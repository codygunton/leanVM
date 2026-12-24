#!/usr/bin/env python3
# Read-only analysis of a linked prover ELF for DecoderExt piece 5's phantom tls_index windows.
# Usage: tlsph.py ELF ASM NAMES RODATA_LEAN OBJDUMP
import re, struct, subprocess, sys, collections

elf_p, asm_p, names_p, rodata_p, objdump = sys.argv[1:6]
B = open(elf_p, 'rb').read()
u16 = lambda o: struct.unpack_from('<H', B, o)[0]
u32 = lambda o: struct.unpack_from('<I', B, o)[0]
u64 = lambda o: struct.unpack_from('<Q', B, o)[0]
PF_X, PF_W, PF_R = 1, 2, 4

phoff, shoff = u64(0x20), u64(0x28)
phentsize, phnum, shentsize, shnum, shstrndx = u16(0x36), u16(0x38), u16(0x3a), u16(0x3c), u16(0x3e)
phdrs = []
for i in range(phnum):
    o = phoff + i * phentsize
    t, fl = u32(o), u32(o + 4)
    off, va, _, fsz, msz, al = (u64(o + 8 + 8 * k) for k in range(6))
    phdrs.append(dict(type=t, flags=fl, off=off, va=va, fsz=fsz, msz=msz, align=al))
shdrs = []
for i in range(shnum):
    o = shoff + i * shentsize
    shdrs.append(dict(name=u32(o), type=u32(o + 4), flags=u64(o + 8), addr=u64(o + 16), off=u64(o + 24),
                      size=u64(o + 32), link=u32(o + 40), info=u32(o + 44), entsize=u64(o + 56)))
strtab_of = lambda s, n: B[s['off'] + n:B.index(b'\0', s['off'] + n)].decode()
for s in shdrs:
    s['nm'] = strtab_of(shdrs[shstrndx], s['name'])
sec = {s['nm']: s for s in shdrs}

def syms(tab):
    s = sec[tab]; st = shdrs[s['link']]; out = []
    for k in range(s['size'] // 24):
        o = s['off'] + 24 * k
        out.append(dict(name=strtab_of(st, u32(o)), info=B[o + 4], shndx=u16(o + 6), value=u64(o + 8), size=u64(o + 16)))
    return out
symtab, dynsym = syms('.symtab'), syms('.dynsym')

relocs = []
for s in shdrs:
    if s['type'] == 4:  # SHT_RELA
        for k in range(s['size'] // 24):
            o = s['off'] + 24 * k
            info = u64(o + 8)
            relocs.append(dict(sec=s['nm'], off=u64(o), type=info & 0xffffffff, sym=dynsym[info >> 32]['name'] if info >> 32 else '', add=u64(o + 16)))

def loaded(va, n):
    """The n bytes the loader maps at va from a PT_LOAD segment (file bytes, then zero fill), with the segment."""
    for p in phdrs:
        if p['type'] == 1 and p['va'] <= va and va + n <= p['va'] + p['msz']:
            out = bytes(B[p['off'] + (va + i - p['va'])] if va + i - p['va'] < p['fsz'] else 0 for i in range(n))
            return out, p
    return None, None

def sec_at(va, n=1):
    return [s['nm'] for s in shdrs if s['flags'] & 2 and s['addr'] < va + n and va < s['addr'] + max(s['size'], 1)]

apart = lambda a, n, b, m: a + n <= b or b + m <= a
hx = lambda b: ' '.join(f'{x:02x}' for x in b)

print('== ELF', elf_p)
print('PT_LOAD segments:')
for i, p in enumerate(phdrs):
    if p['type'] == 1:
        f = ''.join(c for c, bit in (('R', PF_R), ('W', PF_W), ('E', PF_X)) if p['flags'] & bit)
        print(f'  phdr {i}: vaddr {p["va"]:#x} filesz {p["fsz"]:#x} memsz {p["msz"]:#x} flags {f} sections {sec_at(p["va"], p["msz"])}')
tls = [p for p in phdrs if p['type'] == 7]
print('PT_TLS:', [(hex(p['va']), hex(p['msz']), p['align']) for p in tls])
print('dynamic relocation types:', dict(collections.Counter((r['sec'], r['type']) for r in relocs)))
print('TLS dynamic relocations (DTPMOD64 16, DTPOFF64 17, TPOFF64 18):',
      [(r['sec'], hex(r['off']), r['type'], r['sym']) for r in relocs if r['type'] in (16, 17, 18)])
print('.rela.plt:', [(hex(r['off']), r['type'], r['sym']) for r in relocs if r['sec'] == '.rela.plt'])

# --- (1) the candidate windows: 16-aligned, all 16 loaded bytes zero, in a PF_R, !PF_W, !PF_X segment, no reloc.
cands = []
for p in phdrs:
    if p['type'] == 1 and not p['flags'] & (PF_W | PF_X):
        va = (p['va'] + 15) // 16 * 16
        while va + 16 <= p['va'] + p['msz']:
            bs, _ = loaded(va, 16)
            if bs == bytes(16) and all(apart(va, 16, r['off'], 8) for r in relocs):
                cands.append(va)
            va += 16
print('candidate windows (16-aligned, 16 zero loaded bytes, R-only segment, no reloc):', len(cands))
print('  first 24:', [(hex(v), sec_at(v, 16)) for v in cands[:24]])

tlsIndexSyms = re.findall(r'"([^"]+@TLSLD)"', open(sys.argv[6]).read()) if len(sys.argv) > 6 else []
print('tlsIndexSyms from', sys.argv[6] if len(sys.argv) > 6 else '-', len(tlsIndexSyms))
win = dict(zip(tlsIndexSyms, cands[:len(tlsIndexSyms)]))

# --- regions to be apart from
runtimeSyms = ["malloc", "calloc", "realloc", "posix_memalign", "free", "memcpy", "memmove", "memset", "bcmp",
               "syscall", "log10", "__cxa_thread_atexit_impl", "__tls_get_addr"]
got = collections.defaultdict(list)
for r in relocs:
    if r['type'] in (6, 7) and r['sym'] in runtimeSyms:  # GLOB_DAT, JUMP_SLOT
        got[r['sym']].append(r['off'])
print('runtimeSyms GOT slots (GLOB_DAT 6 / JUMP_SLOT 7):', {k: [hex(x) for x in v] for k, v in got.items()},
      'missing:', [l for l in runtimeSyms if l not in got])

rod = open(rodata_p).read()
data_labels = re.findall(r'\("([^"]+)", \[', rod[rod.index('def proverData0'):rod.index('def proverData :')])
static = {}
for l in data_labels:
    s = [x for x in symtab if x['name'] == l and x['shndx'] != 0]
    static[l] = (s[0]['value'], s[0]['size'], sec_at(s[0]['value'])) if len(s) == 1 else None
print('proverData statics (symtab):')
for l, v in static.items():
    print(f'  {l}: ' + (f'{v[0]:#x} size {v[1]} {v[2]}' if v else 'NOT FOUND / not unique'))

# the input section of each table label of Rodata.lean in the pinned assembly
labels_rod = set(re.findall(r'\("([^"]+)", \[', rod))
cur, lab_sec = None, {}
for line in open(asm_p):
    m = re.match(r'\s*\.section\s+([^,\s]+)', line)
    if m: cur = m.group(1); continue
    m = re.match(r'\s*\.(text|data|bss)\s*$', line)
    if m: cur = '.' + m.group(1); continue
    m = re.match(r'([^\s:#"]+):', line)
    if m and m.group(1) in labels_rod: lab_sec[m.group(1)] = cur
print('Rodata.lean table/static labels:', len(labels_rod), 'found in asm:', len(lab_sec),
      'input section kinds:', dict(collections.Counter(next((k for k in ('.rodata', '.data.rel.ro', '.data', '.bss', '.tdata', '.tbss') if s and (s == k or s.startswith(k + '.'))), s) for s in lab_sec.values())))
print('  not found in asm:', sorted(labels_rod - set(lab_sec))[:20])

print('== (1)/(2) the windows')
rw = [p for p in phdrs if p['type'] == 1 and p['flags'] & PF_W]
names_rw = ['.tdata', '.tbss', '.init_array', '.fini_array', '.data.rel.ro', '.dynamic', '.got', '.got.plt', '.data', '.bss']
ws = list(win.items())
for l, va in ws:
    bs, p = loaded(va, 16)
    fo = p['off'] + va - p['va']
    f = ''.join(c for c, bit in (('R', PF_R), ('W', PF_W), ('E', PF_X)) if p['flags'] & bit)
    in_file = va + 16 <= p['va'] + p['fsz']
    checks = dict(
        nowrap=va + 16 < 2 ** 64,
        ronly=p['flags'] == PF_R,
        all_zero=bs == bytes(16), word0_zero=bs[:8] == bytes(8), word8_zero=bs[8:] == bytes(8),
        no_reloc=all(apart(va, 16, r['off'], 8) for r in relocs),
        apart_windows=all(apart(va, 16, v2, 16) for l2, v2 in ws if l2 != l),
        apart_rw_segments=all(apart(va, 16, q['va'], q['msz']) for q in rw),
        apart_rw_sections=all(apart(va, 16, sec[n]['addr'], sec[n]['size']) for n in names_rw if n in sec),
        apart_statics=all(v and apart(va, 16, v[0], max(v[1], 1)) for v in static.values()),
        apart_got_slots=all(apart(va, 16, a, 8) for v in got.values() for a in v),
        apart_rodata_sec=apart(va, 16, sec['.rodata']['addr'], sec['.rodata']['size']),
    )
    print(f'{l}\n  vaddr {va:#x}..{va + 16:#x} file offset {fo:#x} (in file: {in_file}) segment vaddr {p["va"]:#x} flags {f} section {sec_at(va, 16)}')
    print(f'  bytes 0..7: {hx(bs[:8])} | bytes 8..15: {hx(bs[8:])} | file {hx(B[fo:fo + 16])}')
    print('  checks:', checks, 'ALL OK' if all(checks.values()) else 'FAIL')

# --- (3) the relaxed sites against the ingested code's pairs
print('== (3) relaxed sites')
ingested = {}
for line in open(names_p):
    if line.startswith('#') or not line.strip(): continue
    f = line.split()
    ingested[f[0]] = f[-1]
pairs = []  # (func, sym, asm line, dtpoff operand)
cur = None; lines = open(asm_p).read().split('\n'); funcs = set()
for i, line in enumerate(lines):
    m = re.match(r'\s*\.type\s+([^,]+),@function', line)
    if m: funcs.add(m.group(1))
    m = re.match(r'([^\s:#"]+):', line)
    if m and m.group(1) in funcs: cur = m.group(1)
    m = re.match(r'\s*leaq\s+(\S+@TLSLD)\(%rip\), %rdi', line)
    if m:
        ok = lines[i + 1].strip() == 'callq\t__tls_get_addr@PLT'
        nxt = next((lines[j] for j in range(i + 2, i + 6) if '@DTPOFF' in lines[j]), '')
        d = re.search(r'(\S+?)@DTPOFF(\+\d+)?\(%rax\)', nxt)
        pairs.append(dict(func=cur, sym=m.group(1), line=i + 1, call_ok=ok, dtp=(d.group(1), int(d.group(2) or 0)) if d else None))
print('asm pairs (leaq S@TLSLD(%rip),%rdi):', len(pairs), 'followed by callq __tls_get_addr@PLT:', sum(p['call_ok'] for p in pairs))
ing_pairs = [p for p in pairs if ingested.get(p['func']) == '1']
all_pairs = pairs
other_pairs = [p for p in pairs if ingested.get(p['func']) != '1']
print('in ingested functions (prover-names INGESTED 1):', len(ing_pairs), 'elsewhere:', len(other_pairs),
      collections.Counter((p['func'][:60], ingested.get(p['func'])) for p in other_pairs))
per_sym = collections.Counter(p['sym'] for p in ing_pairs)
print('ingested pairs per tlsIndexSym:')
for l in tlsIndexSyms: print(f'  {per_sym[l]:3d} {l}')
print('  syms of ingested pairs not in tlsIndexSyms:', set(per_sym) - set(tlsIndexSyms))

fsyms = [s for s in symtab if s['info'] & 0xf == 2 and s['shndx'] != 0 and s['size'] > 0]
byname = collections.defaultdict(list)
for s in fsyms: byname[s['name']].append(s)
text = sec['.text']; tb = B[text['off']:text['off'] + text['size']]
pat = bytes([0x66, 0x66, 0x66, 0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0])
sites = [text['addr'] + m.start() for m in re.finditer(re.escape(pat), tb)]
def func_at(a):
    return [s['name'] for s in fsyms if s['value'] <= a < s['value'] + s['size']]
print('relaxed 12-byte sites in .text:', len(sites))
# disassembly of the instruction after each site, and any call to __tls_get_addr anywhere
dis = subprocess.run([objdump, '-d', '--no-show-raw-insn', '-j', '.text', elf_p], capture_output=True, text=True).stdout
ins = {}
for ln in dis.split('\n'):
    m = re.match(r'\s*([0-9a-f]+):\s+(.*)$', ln)
    if m: ins[int(m.group(1), 16)] = m.group(2).strip()
calls_tga = [ln for ln in dis.split('\n') if '__tls_get_addr' in ln]
print('instructions in .text naming __tls_get_addr:', len(calls_tga), calls_tga[:5])
tlsblock = None
if tls:
    t = tls[0]; al = max(t['align'], 1); tlsblock = (t['msz'] + al - 1) // al * al
tlsvalue = {s['name']: s['value'] for s in symtab if s['info'] & 0xf == 6 and s['shndx'] != 0}
by_func_sites = collections.defaultdict(list)
for a in sites:
    f = func_at(a); by_func_sites[f[0] if len(f) == 1 else tuple(f)].append(a)
by_func_pairs = collections.defaultdict(list)
for p in all_pairs: by_func_pairs[p['func']].append(p)
addrs = sorted(ins)
import bisect
mapping, bad = [], []
for f in sorted(set(by_func_pairs) | set(by_func_sites), key=str):
    ss, ps = sorted(by_func_sites.get(f, [])), by_func_pairs.get(f, [])
    if len(ss) != len(ps): bad.append((f, len(ss), len(ps))); continue
    for a, p in zip(ss, ps):
        exp = None
        if p['dtp'] and p['dtp'][0] in tlsvalue:
            exp = tlsvalue[p['dtp'][0]] - tlsblock + p['dtp'][1]
        k = bisect.bisect_left(addrs, a + 12); nxt, got_d = '?', None
        for q in addrs[k:k + 6]:
            dm = re.search(r'(-?0x[0-9a-f]+)\(%rax\)', ins[q])
            if dm: nxt, got_d = ins[q], int(dm.group(1), 16); break
        mapping.append((a, f, p['sym'], p['line'], nxt, exp, got_d, exp is not None and exp == got_d, ingested.get(f) == '1', p['dtp']))
print('functions where relaxed-site count != ingested pair count:', bad)
print('mapping (linked site -> function, asm line, tls_index label; next insn; expected tpoff; seen; ok):')
for m in mapping:
    print(f'  {"ING" if m[8] else "non"} {m[0]:#x} line {m[3]} {m[2].split("@")[0][-48:]}@TLSLD | {m[1][:70]} | {m[4]} | {m[5] if m[5] is None else hex(m[5] & 0xffffffffffffffff)} {m[6] if m[6] is None else hex(m[6] & 0xffffffffffffffff)} {m[7]}')
print('sites mapped:', len(mapping), 'tpoff confirmed:', sum(m[7] for m in mapping))
sites_outside = [a for a in sites if not any(a == m[0] for m in mapping)]
print('relaxed sites not mapped to an ingested pair:', [(hex(a), func_at(a)) for a in sites_outside])
print('per tlsIndexSym linked sites (ingested, all):', {l.split('@')[0][-40:]: (sum(1 for m in mapping if m[2] == l and m[8]), sum(1 for m in mapping if m[2] == l)) for l in tlsIndexSyms})
print('DTPOFF symbol of each pair == its TLSLD symbol:', all(m[9] and m[9][0] + '@TLSLD' == m[2] for m in mapping))
print('tpoff per tls symbol:', {k.split('@')[0][-40:]: hex(v - tlsblock) for k, v in tlsvalue.items()})
