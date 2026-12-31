"""Changed copies of a record, for the tool's own test: each must be refused. A copy shares no file with the record."""
import json, os, shutil, struct

H = lambda s: int(s, 16); hx = lambda n: f'{n:#x}'

class Record:
    def __init__(s, src, dst):
        shutil.rmtree(dst, ignore_errors=True); shutil.copytree(src, dst, copy_function=shutil.copyfile); os.chmod(dst, 0o700); s.dir = dst; s.r = json.load(open(dst + '/record.json')); s.img = json.load(open(dst + '/image.json')); s.base = H(s.r['base'])
    def stop(s, id): return next(x for x in s.r['stops'] if x['id'] == id)
    def place(s, st, a):
        """The page of the address `a` at the stop `st`: its index in the file of page numbers, and its number."""
        g = next(g for g in st['regions'] if H(g['start']) <= a < H(g['end'])); i = H(g['first']) + (a - H(g['start'])) // 4096
        with open(f'{s.dir}/{st["pages"]}', 'rb') as f: f.seek(4 * i); return i, struct.unpack('<I', f.read(4))[0]
    def read(s, st, a, n):
        o = b''
        with open(s.dir + '/mem.bin', 'rb') as f:
            while len(o) < n: x = a + len(o); f.seek(4096 * s.place(st, x)[1] + x % 4096); o += f.read(min(n - len(o), 4096 - x % 4096))
        return o
    def write(s, st, a, b):
        """The bytes `b` (in one page) at `a`, at this stop alone: a new page."""
        i, j = s.place(st, a)
        with open(s.dir + '/mem.bin', 'r+b') as f:
            f.seek(4096 * j); p = bytearray(f.read(4096)); p[a % 4096:a % 4096 + len(b)] = b; assert len(p) == 4096; f.seek(0, 2); new = f.tell() // 4096; f.write(p)
        with open(f'{s.dir}/{st["pages"]}', 'r+b') as f: f.seek(4 * i); f.write(struct.pack('<I', new))
    def label(s, l):
        im = s.img
        for k, n in (('functions', 'sym'), ('tables', 'label'), ('labels', 'label')):
            for x in im[k]:
                if x[n] == l: return s.base + H(x['vaddr'])
        for o in im['objects']:
            for x in o['labels']:
                if x['label'] == l: return s.base + H(o['vaddr']) + H(x['off'])
        raise KeyError(l)
    def save(s): json.dump(s.r, open(s.dir + '/record.json', 'w'))
    # the changes
    def register(s, id, r, v): st = s.stop(id); st['threads'][0]['gpr'][r] = hx(v(H(st['threads'][0]['gpr'][r])) if callable(v) else v)
    def flag(s, id, bit): t = s.stop(id)['threads'][0]; t['rflags'] = hx(H(t['rflags']) ^ 1 << bit)
    def flip(s, id, a): st = s.stop(id); s.write(st, a, bytes([s.read(st, a, 1)[0] ^ 1]))
