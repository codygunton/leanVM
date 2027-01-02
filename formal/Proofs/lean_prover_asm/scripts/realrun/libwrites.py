#!/usr/bin/env python3
"""libwrites.py record TRACE | table TRACE...: the bytes that the C library's calls write on a real run, by whose they are.

`record TRACE` makes a record of the trace (traces.json) with the entry and the return of the first calls of the library functions in `CALLS` (at most `SITES` places each), in
`$REALRUN_RECORDS/scratch/libwrites/TRACE` (outside the repository; it holds the process's memory).
`table TRACE...` compares, for each call with an entry and a return stop of the same thread, the memory at the entry and at the return, and says where each changed byte lies:
  errno(self), tls(self)       the calling thread's `errno` word `tp-0x108` or program TLS block `[tp-0xa0, tp)` (the thread model's own bytes)
  errno(other), tls(other), stack(other)   the same of another thread, or another thread's usable stack `[lo, tp-0x130)` (a worker's) or its mapping (thread 0's)
  live     inside a block of the heap that the C library handed out (at the entry or at the return)
  own      a data region that is neither the program's file nor a stack (the C library's and the loader's data, the heap's free memory)
  stack<   the calling thread's stack below its RSP at the entry (the callee's frames)
  stack>   the calling thread's stack above RSP (the caller's frames: a buffer the call was given)
  tcb      a worker's stack mapping above its usable stack `[tp-0x130, hi)`: its static TLS of the C library and its `struct pthread`
  OTHER    any other byte: the program's file (its `.data`, `.bss`, GOT) or an unmapped byte
The bytes that other threads write between the two stops are in the table too: the column `threads that moved` counts the other threads whose RIP or RSP changed between the two stops.
Nothing here is a premise: it is the measurement that `OwnApart` could fail on (a byte that the library writes and the model does not give it). Only calls with a recorded return can be measured, the first
`SITES` places of each function of `CALLS` that the trace reaches.
"""
import json, os, struct, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H]; sys.dont_write_bytecode = True
import record as rec
R = os.path.realpath(os.environ.get('REALRUN_RECORDS') or os.path.expanduser('~/.cache/leanvm-realrun'))
T = json.load(open(H + '/traces.json'))
PROG, STATICS, ERRNO = 0xa0, 0x130, 0x108   # the recorded instance (REALRUN-LAYOUT.md)
SITES = 3
CALLS = ['pthread_create', 'pthread_setspecific', 'pthread_key_create', 'syscall', 'posix_memalign', 'malloc', 'calloc', 'realloc', 'free', 'memcpy', 'memmove', 'memset']

def sites(fn):
    elf = f'{R}/elf/wave0.elf'
    out = subprocess.run([sys.executable, H + '/record.py', '--elf', elf, '--out', '/tmp/none', '--calls', fn], capture_output=True, text=True).stdout.splitlines()
    return [l.split()[0] for l in out if l.strip() and l.split()[0] != '']

def record(name):
    t = T[name]; places = []
    for fn in CALLS:
        for site in sites(fn)[:SITES]:
            places += [site, f'{fn}=<{site}', f'ret<{fn}=<{site}']
    places = list(dict.fromkeys(places))
    out = f'{R}/scratch/libwrites/{name}'; os.makedirs(os.path.dirname(out), exist_ok=True)
    q = f'{out}.req'
    with open(q, 'w') as f:
        for p in places: f.write(json.dumps(rec.request(p)) + '\n')
    g = f'{R}/guests/{t["guest"]}'
    subprocess.run(['rm', '-rf', out + '.new'], check=True)
    subprocess.run([sys.executable, H + '/record.py', '--elf', f'{R}/elf/{t["elf"]}', '--out', out + '.new', '--trace', name, '--heap', '--cpus', str(t['cpus']), '--request', q, '--',
                    *({'GUEST': g, 'OUT': '/tmp/libwrites-out'}.get(x, x) for x in t['args'])], check=True)
    subprocess.run(['rm', '-rf', out], check=True); os.rename(out + '.new', out)

class Rec:
    def __init__(s, d):
        s.d = d; s.j = json.load(open(d + '/record.json')); s.mem = open(d + '/mem.bin', 'rb'); s.pg = {}; s.lv = {}
    def stop(s, i): return s.j['stops'][i]
    def pages(s, st):
        n = st['pages']
        if n not in s.pg: b = open(f'{s.d}/{n}', 'rb').read(); s.pg[n] = struct.unpack(f'<{len(b) // 4}I', b)
        return s.pg[n]
    def live(s, st):
        h = st.get('heap')
        if not h or not h.get('live'): return []
        b = open(f'{s.d}/{h["live"]}', 'rb').read(); v = struct.unpack(f'<{len(b) // 8}Q', b)
        return [(v[2 * k], v[2 * k + 1]) for k in range(len(v) // 2)]
    def page(s, no): s.mem.seek(4096 * no); return s.mem.read(4096)

hx = lambda x: int(x, 16)

def regions(st): return [(hx(g['start']), hx(g['end']), g['perms'], g['name'], None if g['first'] is None else hx(g['first'])) for g in st['regions']]

def changed(r, a, b):
    """The byte ranges that differ between the stops `a` and `b` (dicts), in the regions that can be read."""
    ra = [g for g in regions(a) if g[4] is not None]; pa = r.pages(a); pb = r.pages(b); out = []; starts = [g[0] for g in ra]
    import bisect
    for (s0, e0, pm, nm, first) in regions(b):
        if first is None or pm[2] == 'x': continue
        for k in range((e0 - s0) // 4096):
            addr = s0 + 4096 * k; j = bisect.bisect_right(starts, addr) - 1
            nb = pb[first + k]
            if j >= 0 and addr < ra[j][1]:
                na = pa[ra[j][4] + (addr - ra[j][0]) // 4096]
                if na == nb: continue
                x, y = r.page(na), r.page(nb)
            else:
                if nb == 0: continue
                x, y = bytes(4096), r.page(nb)
            i = 0
            while i < 4096:
                if x[i] != y[i]:
                    j2 = i
                    while j2 < 4096 and x[j2] != y[j2]: j2 += 1
                    if out and out[-1][1] == addr + i: out[-1][1] = addr + j2
                    else: out.append([addr + i, addr + j2])
                    i = j2
                else: i += 1
    return out

def classify(r, a, b, ta):
    """The category function of a byte, by the stop `b`'s threads, the heap's live blocks at `a` and `b`, and the entry's RSP."""
    import bisect
    ths = b['threads']; fs = {t['tid']: hx(t['fs_base']) for t in ths}; rsp = hx(ta['gpr']['rsp']); me = ta['tid']
    rg = regions(b); progname = next((g[3] for g in rg if g[0] == hx(r.j['base'])), None)
    live = sorted(set(r.live(a) + r.live(b))); ls = [p for p, _ in live]
    stacks = [(hx(t['stack']['lo']), hx(t['stack']['hi']), t['tid']) for t in ths]
    blocks = []
    for t in ths:
        tp = hx(t['fs_base']); who = 'self' if t['tid'] == me else 'other'
        blocks += [(tp - PROG, tp, 'tls(' + who + ')'), (tp - ERRNO, tp - ERRNO + 4, 'errno(' + who + ')')]
    own = [(g[0], g[1]) for g in rg if g[2][0] == 'r' and g[3] != progname and 'x' not in g[2] and not any(lo <= g[0] < hi for lo, hi, _ in stacks)]
    def cat(x):
        for (lo, hi, k) in blocks:
            if lo <= x < hi: return k
        for (lo, hi, tid) in stacks:
            if lo <= x < hi:
                tp = fs[tid]
                if lo <= tp < hi and x >= tp - STATICS: return 'tcb'
                if tid != me: return 'stack(other)'
                return 'stack<' if x < rsp else 'stack>'
        j = bisect.bisect_right(ls, x) - 1
        if j >= 0 and x < live[j][0] + live[j][1]: return 'live'
        for (lo, hi) in own:
            if lo <= x < hi: return 'own'
        return 'OTHER'
    return cat

COLS = ('errno(self)', 'tls(self)', 'errno(other)', 'tls(other)', 'stack(other)', 'live', 'own', 'stack<', 'stack>', 'tcb')

def table(names):
    print('| trace | call (place) | thread | threads that moved | changed bytes | ' + ' | '.join(COLS) + ' | OTHER (first) |')
    print('|---|---|---|---|---|' + '---|' * (len(COLS) + 1))
    for n in names:
        r = Rec(f'{R}/scratch/libwrites/{n}'); stops = r.j['stops']; byid = {s['id']: i for i, s in enumerate(stops)}
        for i, s in enumerate(stops):
            if not s['at']['ret'] or s['after'] not in byid: continue
            a = stops[byid[s['after']]]
            if a['tid'] != s['tid']: continue
            fn = s['after'].split('=<')[0]; ta = next(t for t in a['threads'] if t['tid'] == a['tid'])
            cat = classify(r, a, s, ta); ch = changed(r, a, s); cnt = {}; first = []
            for lo, hi in ch:
                x = lo
                while x < hi:
                    c = cat(x); y = x + 1
                    while y < hi and cat(y) == c: y += 1
                    cnt[c] = cnt.get(c, 0) + (y - x)
                    if c == 'OTHER' and len(first) < 2: first.append(f'{x:#x}+{y - x}')
                    x = y
            before = {t['tid']: (t['rip'], t['gpr']['rsp']) for t in a['threads']}
            moved = sum(1 for t in s['threads'] if t['tid'] != s['tid'] and before.get(t['tid']) != (t['rip'], t['gpr']['rsp']))
            where = s['after'].split('=<')[1][-40:]
            other = cnt.get('OTHER', 0)
            print(f'| {n} | {fn} @{where} | tid {s["tid"]} ({len(s["threads"])} thr) | {moved} | {sum(h - l for l, h in ch)} | ' + ' | '.join(str(cnt.get(k, 0)) for k in COLS) + f' | {other} {" ".join(first)} |', flush=True)

if __name__ == '__main__':
    if len(sys.argv) >= 3 and sys.argv[1] == 'record': record(sys.argv[2])
    elif len(sys.argv) >= 3 and sys.argv[1] == 'table': table(sys.argv[2:])
    else: sys.exit(__doc__)
