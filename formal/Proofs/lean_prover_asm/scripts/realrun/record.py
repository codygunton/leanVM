#!/usr/bin/env python3
"""record.py --elf FILE --out DIR [--stop PLACE …] [--request FILE] [--heap] [--cpus N] [--trace NAME] [-- ARG…]: a record of one run (FORMAT.md).

A PLACE is `NAME`, `NAME+0xOFF` or `NAME@K` (the directive K of the ingested code), then `:N` for the N-th arrival (default 1), `=` for the same thread as the stop AFTER, and
`<AFTER`, the PLACE of the stop from which on arrivals are counted; or `ret<AFTER`, the return of the call whose entry is AFTER. NAME is a symbol, a part of exactly one, or a function of
the C library. FILE has requests, a JSON object a line. `--calls SYM` lists the places that call the library's SYM through its GOT slot, and runs nothing.
The program runs with an empty environment, on N processors (default 2), without address randomisation (`--aslr` keeps it).
A record holds the memory of a process: DIR is never inside the repository."""
import argparse, ctypes, hashlib, json, os, re, struct, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, H + '/../p02cert']; sys.dont_write_bytecode = True
import data, layout
from trace import GPR, RF, Heap, Points, Tracee, die, file_id, maps_of, vectors

REPO = os.path.abspath(H + '/../../../../..'); ASM = REPO + '/formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s'
ALLOC = ['malloc', 'calloc', 'realloc', 'posix_memalign', 'free']; hx = lambda n: f'{n:#x}'
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()

def image_of(elf):
    """`image.json`, from the lines of `p02cert/data.py`."""
    out, _, _ = data.lines(elf, ASM, REPO); fun = {}
    for l in subprocess.run(['readelf', '-sW', elf], capture_output=True, text=True, check=True).stdout.splitlines():
        p = l.split()
        if len(p) == 8 and p[3] == 'FUNC': fun.setdefault(p[7].split('@')[0], int(p[2], 0))
    o = dict(version=1, binary_sha256=sha(elf), functions=[], tables=[], objects=[], got=[], tls_index=[], labels=[], dtpoff=[])
    for l in out:
        k, *e = l.split(' ')
        if k == 'F': o['functions'].append(dict(sym=e[0], vaddr=hx(int(e[1])), size=hx(fun[e[0]]), sizes=e[2]))
        elif k == 'T': o['tables'].append(dict(label=e[0], vaddr=hx(int(e[1])), bytes=e[2]))
        elif k == 'S': o['objects'].append(dict(vaddr=hx(int(e[0])), len=hx(int(e[1])), labels=[dict(label=x.rsplit('+', 1)[0], off=hx(int(x.rsplit('+', 1)[1]))) for x in e[2:]]))
        elif k == 'G': o['got'].append(dict(sym=e[0], vaddr=hx(int(e[1]))))
        elif k == 'I': o['tls_index'].append(e[0])
        elif e[0].endswith('@DTPOFF'): o['dtpoff'].append(dict(label=e[0][:-7], off=hx(int(e[1]))))
        else: o['labels'].append(dict(label=e[0], vaddr=hx(int(e[1]))))
    return o

def image(elf):
    """The file with the image of `elf` for the function lists of this checkout, next to `elf`; written if it is not there."""
    lists = ''.join(sha(f'{REPO}/formal/Bridge/ProverAsm/StatementX64/{f}.lean') for f in ('Functions', 'FunctionsMore')); f = f'{os.path.dirname(elf)}/image-{hashlib.sha256((sha(elf) + lists).encode()).hexdigest()[:12]}.json'
    if not os.path.exists(f):
        with open(f'{f}.{os.getpid()}', 'w') as o: json.dump(image_of(elf), o, indent=0)
        os.replace(o.name, f)
    return f

class Names:
    """The places of the program by name."""
    def __init__(s, img):
        s.fn = {f['sym']: (int(f['vaddr'], 16), f['sizes']) for f in img['functions']}; s.at = {l['label']: int(l['vaddr'], 16) for l in img['labels']}
        s.at.update((n, a) for n, (a, _) in s.fn.items()); s.items = None; s.lib = {g['sym'] for g in img['got']} - set(s.at)
    def code(s, sym):
        """The directives of the ingested code of `sym`: (what, address)."""
        if s.items is None: s.items = layout.code_labels(ASM, {n: c for _, n, c, _ in layout.functions(REPO)})
        a, z = s.fn[sym]; o = []; i = 0
        for k, x in s.items[sym]:
            if k == 'L':
                if not x.startswith(('.Ltmp', '.Lfunc_begin')): o.append((x + ':', a))
            elif k == 'A' and a % x == 0: pass
            else: o.append((x if k != 'A' else '.p2align', a)); a += int(z[i], 16); i += 1
        if i != len(z): die(f'{sym}: {i} directives with a size, {len(z)} sizes')
        return o
    def find(s, n):
        """The symbol with the name `n`, or the only one that has `n` in its name; else a function of the C library, whose address the loader knows."""
        c = [n] if n in s.at or n in s.lib else [x for x in s.at if n in x]
        if len(c) != 1: die(f'{len(c)} symbols for {n}' + ''.join('\n  ' + x for x in c[:20]))
        return c[0]
    def place(s, q):
        """A request (FORMAT.md) with its address in the file."""
        o = dict(sym=None, off=None, vaddr=None, directive=None, nth=q.get('nth', 1), same_thread=q.get('same_thread', False), ret=q.get('ret', False))
        if not o['ret']:
            n = o['sym'] = s.find(q['sym']); k = q.get('directive'); off = q.get('off') or 0; off = off if isinstance(off, int) else int(off, 16)
            if k is not None:
                code = s.code(n)
                if k >= len(code): die(f'{n} has {len(code)} directives')
                off = code[k][1] - s.at[n]
            elif not off and n in s.fn: k = 0
            o.update(off=hx(off), directive=k, vaddr=hx(s.at[n] + off) if n in s.at else None)
        elif not q.get('after'): die(f'{q["id"]}: a return of no call')
        if q.get('alone') and not q.get('after'): die(f'{q["id"]}: alone from no stop on')
        return dict(id=q['id'], after=q.get('after'), at=o, **{'alone': True} if q.get('alone') else {})

def request(text):
    """A request from its place written out."""
    m = re.fullmatch(r'(ret|(.+?)(?:\+(0x[0-9a-f]+)|@(\d+))?(?::(\d+))?(=)?)(?:<(.+))?', text)
    return dict(id=text, sym=m[2], off=m[3], directive=m[4] and int(m[4]), nth=int(m[5] or 1), same_thread=bool(m[6]), ret=m[1] == 'ret', after=m[7])

def libraries(maps, elf):
    o = []
    for ident in dict.fromkeys(m['file'] for m in maps if m['file'][1] and 'x' in m['perms']):
        if ident == file_id(elf): continue
        ms = [m for m in maps if m['file'] == ident]; path = ms[0]['name']; base = ms[0]['start'] - ms[0]['off']
        if file_id(path) != ident: die(f'the file of the mapping {path} is not there')
        df = [l.split() for l in subprocess.run(['objdump', '-d', '--no-show-raw-insn', path], capture_output=True, text=True, check=True).stdout.splitlines() if re.search(r'\t(std|cld)\s*$', l)]
        o.append(dict(name=os.path.basename(path), path=path, sha256=sha(path), base=base, df_sites=[dict(addr=hx(base + int(w[0][:-1], 16)), op=w[-1]) for w in df], ident=ident))
    return o

def asked(libs, syms):
    """The address of each function by `dlsym`, in this process, which loads the same files; moved to the bases of the other one. No slot of the program is read."""
    if 'GLIBC_TUNABLES' in os.environ: die('GLIBC_TUNABLES is set: the loader could choose other functions here')
    o = {}
    for l in libs:
        try: h = ctypes.CDLL(l['path'])
        except OSError: die(f'{l["path"]} can not be loaded')
        mine = [m for m in maps_of('self') if m['file'] == l['ident']]; base = mine[0]['start'] - mine[0]['off']
        for s in syms:
            if s in o: continue
            try: a = ctypes.cast(h[s], ctypes.c_void_p).value
            except AttributeError: continue
            if any(m['start'] <= a < m['end'] for m in mine): o[s] = a - base + l['base']
    return o

class Pages:
    """`mem.bin`: each page once."""
    def __init__(s, path): s.f = open(path, 'wb'); s.f.write(bytes(4096)); s.at = {hashlib.blake2b(bytes(4096), digest_size=16).digest(): 0}
    def number(s, b):
        k = hashlib.blake2b(b, digest_size=16).digest(); j = s.at.get(k)
        if j is None: j = s.at[k] = len(s.at); s.f.write(b)
        return j

def regions_of(tr, maps, pages, path):
    """All mappings; the page numbers of what can be read go to `path`. An anonymous page that the kernel never made is zeros and is not read."""
    o = []; n = 0
    with open(path, 'wb') as f, open(f'/proc/{tr.pid}/pagemap', 'rb', 0) as pm:
        for m in maps:
            first = None; k = (m['end'] - m['start']) // 4096
            if m['perms'][0] == 'r' and m['name'] not in ('[vvar]', '[vvar_vclock]', '[vsyscall]'):
                first = n; n += k; there = struct.unpack(f'<{k}Q', os.pread(pm.fileno(), 8 * k, m['start'] // 4096 * 8)); num = [0] * k
                for i in range(0, k, 256):
                    e = min(i + 256, k)
                    if not m['file'][1] and not any(there[i:e]): continue
                    b = tr.read(m['start'] + 4096 * i, 4096 * (e - i))
                    if len(b) != 4096 * (e - i): die(f'the memory at {m["start"] + 4096 * i:#x} can not be read')
                    for j in range(i, e): num[j] = pages.number(b[4096 * (j - i):4096 * (j - i + 1)])
                f.write(struct.pack(f'<{k}I', *num))
            o.append(dict(start=hx(m['start']), end=hx(m['end']), perms=m['perms'], name=m['name'], first=None if first is None else hx(first)))
    return o

def live_file(heap, path):
    l = sorted(heap.blocks().items())
    with open(path, 'wb') as f: f.write(struct.pack(f'<{2 * len(l)}Q', *(x for e in l for x in e)))
    return dict(live=os.path.basename(path), count=len(l), how=heap.HOW)

def state(tr, out, i, q, tid, heap, pages):
    """The state of all threads, and all memory that can be read."""
    maps = maps_of(tr.pid); ths = []
    for t in [tid] + sorted(x for x in tr.stopped if x != tid):
        r = tr.regs(t); mx, z = vectors(t); s = next((m for m in maps if m['start'] <= r['rsp'] < m['end']), None)
        ths.append(dict(tid=t, fs_base=hx(r['fs_base']), gs_base=hx(r['gs_base']), rip=hx(r['rip']), gpr={k: hx(r[k]) for k in GPR}, rflags=hx(r['eflags'] & ~RF), mxcsr=hx(mx),
            zmm=[hx(v) for v in z], stack=s and dict(lo=hx(s['start']), hi=hx(s['end']))))
    return dict(q, tid=tid, pc=ths[0]['rip'], threads=ths, pages=f'pages{i}.bin', regions=regions_of(tr, maps, pages, f'{out}/pages{i}.bin'),
        heap=None if heap is None else live_file(heap, f'{out}/live{i}.bin'))

def run(argv, elf, img, places, out, cpus, aslr, trace_heap):
    tr = Tracee(argv, cpus, aslr); heap = None; stops = []; pages = Pages(f'{out}/mem.bin')
    try:
        base = tr.base; seg = [m for m in maps_of(tr.pid) if m['file'] == file_id(elf) and 'x' in m['perms']]; lo, hi = seg[0]['start'], seg[-1]['end']; pts = Points(tr)
        # the call of the entry: the libraries are there, no code of the prover has run, one thread
        start = base + next(int(l['vaddr'], 16) for l in img['labels'] if l['label'] == 'wave0_call_entry'); pts.add(start); t, c = tr.event()
        if c != 'int3' or len(tr.known) != 1: die('the program does not come to the call of the entry')
        pts.arrive(t); pts.remove(start); libs = libraries(maps_of(tr.pid), elf); fn = asked(libs, [g['sym'] for g in img['got']])
        imports = [dict(sym=g['sym'], slot=hx(base + int(g['vaddr'], 16)), addr=hx(fn[g['sym']]) if g['sym'] in fn else None) for g in img['got']]
        if trace_heap: heap = Heap(tr, pts, {n: fn[n] for n in ALLOC}, lo, hi)
        wait = []; rest = list(places)
        def arm(q, t=None):
            """The stop `q` is counted from now on; `t`: the thread of the stop before."""
            r = tr.regs(t) if q['at']['ret'] else None; at = q['at']
            a = tr.word(r['rsp']) if r else base + int(at['vaddr'], 16) if at['vaddr'] else fn[at['sym']] + int(at['off'], 16)
            wait.append(dict(q=q, a=a, n=0, tid=t if at['ret'] or at['same_thread'] else None, rsp=r and r['rsp'] + 8, alone=t if q.get('alone') else None)); rest.remove(q); pts.add(a)
        for q in [q for q in rest if not q['after']]: arm(q)
        while wait:
            t, c = tr.event()
            if c is None: break
            if heap and c in (0, 1, 2): heap.event(t, c); continue
            if c != 'int3': die(f'a stop with no reason ({c})')
            a, r = pts.arrive(t); hits = []
            for w in wait:
                if w['a'] == a and w['tid'] in (None, t) and w['rsp'] in (None, r['rsp']):
                    w['n'] += 1
                    if w['n'] == w['q']['at']['nth']: hits.append(w)
            if hits:
                if heap: heap.back(t); heap.settle()
                pts.hide()
                for w in hits:
                    if w['q']['at']['ret']: w['q']['at']['vaddr'] = hx(a - base)
                    stops.append(state(tr, out, len(stops), w['q'], t, heap, pages)); wait.remove(w)
                pts.show()
                for w in hits:
                    for q in [q for q in rest if q['after'] == w['q']['id']]: arm(q, t)
                tr.alone = {w['alone'] for w in wait if w['alone']}
                if not any(w['a'] == a for w in wait) and not (heap and a in heap.at): pts.remove(a)
            if heap and a in heap.at: heap.entry(t, heap.at[a], r)
            pts.go(t, a)
        missed = [w['q']['id'] for w in wait] + [q['id'] for q in rest]
        return dict(base=hx(base), libs=[{k: v if k != 'base' else hx(v) for k, v in l.items() if k != 'ident'} for l in libs], imports=imports, missed=missed, stops=stops), heap
    finally: tr.kill()

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('--elf', required=True); ap.add_argument('--out'); ap.add_argument('--stop', action='append', default=[]); ap.add_argument('--calls')
    ap.add_argument('--request'); ap.add_argument('--trace', default='none'); ap.add_argument('--heap', action='store_true'); ap.add_argument('--cpus', type=int, default=2)
    ap.add_argument('--aslr', action='store_true'); ap.add_argument('args', nargs='*')
    a = ap.parse_args(); elf = os.path.realpath(a.elf)
    img = json.load(open(image(elf))); names = Names(img)
    if a.calls:
        for f in names.fn:
            for k, (x, at) in enumerate(names.code(f)):
                if re.fullmatch(rf'(call|jmp)q\s+\*{re.escape(a.calls)}@GOTPCREL\(%rip\)', x): print(f'{f}@{k}  {at:#x}  {x.split()[0]}')
        sys.exit()
    want = [request(p) for p in a.stop] + ([json.loads(l) for l in open(a.request) if l.strip()] if a.request else [])
    if not a.out or not want: die('--out, and --stop or --request')
    ids = {q['id']: q for q in want}
    if any(ids[q['id']] != q for q in want): die('two requests with one id')
    for q in want:
        if q.get('after') and q['after'] not in ids: die(f'{q["id"]} is after {q["after"]}, which is not requested')
    out = os.path.realpath(a.out)
    if (out + '/').startswith(REPO + '/'): die('a record is never inside the repository')
    places = [names.place(q) for q in ids.values()]; os.makedirs(out, mode=0o700, exist_ok=True)
    for f in os.listdir(out):
        if re.fullmatch(r'(mem|(pages|live)\d+)\.bin|(record|image)\.json', f): os.unlink(f'{out}/{f}')
    r, heap = run([elf, *a.args], elf, img, places, out, a.cpus, a.aslr, a.heap)
    json.dump(dict(version=2, trace=a.trace, made_up=False, binary_sha256=sha(elf), argv=['wave0.elf', *a.args], **r), open(out + '/record.json', 'w'), indent=1); json.dump(img, open(out + '/image.json', 'w'), indent=0)
    for s in r['stops']: print(f'{s["id"]}: pc {s["pc"]}, {len(s["threads"])} thread(s)' + (f', {s["heap"]["count"]} live blocks' if s['heap'] else ''))
    for m in r['missed']: print(f'{m}: not reached')
    if heap and heap.odd: print('freed, and never seen as given: ' + ', '.join(f'{p:#x} by {n}, called before {hx(a - int(r["base"], 16))}' for n, p, a in heap.odd[:5]))
