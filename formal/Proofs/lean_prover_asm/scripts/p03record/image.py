"""The parts of an ELF file that a recording needs: its segments, its first bytes in memory, the slots of its imports and its thread-local segment."""
import struct

def die(m): raise SystemExit(f'p03record: {m}')
def cstr(b, o): return b[o:b.index(b'\0', o)].decode()

class Image:
    """`main`: a position-independent executable, with the tables that only the image needs; a library gives its program headers alone."""
    def __init__(s, raw, main):
        s.raw = raw; u = lambda f, o: struct.unpack_from('<' + f, raw, o)
        if raw[:7] != b'\x7fELF\x02\x01\x01' or u('HH', 16) != (3, 62): die('not a position-independent x86-64 ELF file')
        phoff, = u('Q', 32); phentsize, phnum = u('HH', 54)
        s.ph = [dict(zip(('type', 'flags', 'off', 'va', 'pa', 'filesz', 'memsz', 'align'), u('IIQQQQQQ', phoff + phentsize * i))) for i in range(phnum)]
        s.loads = [p for p in s.ph if p['type'] == 1]
        if not main: return
        s.top = max(p['va'] + p['memsz'] for p in s.loads); start = bytearray(s.top + 8)
        for p in s.loads: start[p['va']:p['va'] + p['filesz']] = raw[p['off']:p['off'] + p['filesz']]
        s.start = bytes(start)   # the memory before any relocation
        s.interp = next((cstr(raw, p['off']) for p in s.ph if p['type'] == 3), None) or die('no loader is named')
        tls = [p for p in s.ph if p['type'] == 7]
        if len(tls) != 1: die(f'{len(tls)} thread-local segments')
        s.tls = tls[0]; al = max(1, tls[0]['align']); s.tls_size = (tls[0]['memsz'] + al - 1) // al * al
        sh = [dict(zip(('name', 'type', 'flags', 'addr', 'off', 'size', 'link', 'info', 'align', 'entsize'), u('IIQQQQIIQQ', u('Q', 40)[0] + 64 * i))) for i in range(u('H', 60)[0])]
        def syms(t):
            for h in sh:
                if h['type'] == t:
                    st = sh[h['link']]['off']; return [(cstr(raw, st + n), i, x, v, z) for n, i, _, x, v, z in (u('IBBHQQ', h['off'] + 24 * k) for k in range(h['size'] // 24))]
            return []
        s.symtab, dyn = syms(2), syms(11)
        s.relas = [(o, i >> 32, i & 0xffffffff, a) for h in sh if h['type'] == 4 for o, i, a in (u('QQQ', h['off'] + 24 * k) for k in range(h['size'] // 24))]
        s.slots = [(dyn[y][0], o) for o, y, t, _ in s.relas if t in (6, 7)]
        s.objects = {n for n, i, _, _, _ in dyn if i & 15 == 1}   # imports of data, as `stderr`: no function is bound
    def symbol(s, name):
        at = {v for n, _, x, v, _ in s.symtab if n == name and x}
        if len(at) != 1: die(f'{len(at)} symbols {name}')
        return at.pop()
    def call_sites(s, to):
        """The places in the code where the five bytes of `call to` are."""
        o = []
        for p in s.loads:
            if p['flags'] & 1:
                b = s.raw[p['off']:p['off'] + p['filesz']]; i = b.find(b'\xe8')
                while 0 <= i <= len(b) - 5:
                    if p['va'] + i + 5 + struct.unpack_from('<i', b, i + 1)[0] == to: o.append(p['va'] + i)
                    i = b.find(b'\xe8', i + 1)
        return o
