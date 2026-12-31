#!/usr/bin/env python3
"""made_up.py DIR: a small record **of no process** (FORMAT.md), for the reader's own tests: `keccak_f` at its entry and at its return, two threads, the slot of `memcpy`."""
import json, os, struct, sys

SYM = '_RNvCs98BHyqgxN8V_20keccak256_x86v3clmul8keccak_f'; RC = '.Lanon.94652743c5a109e45c8ff487e7f2c5e1.142'
SIZES = '1222214344474355334475535533444553753344534755334455347553343737373573555636356363633536363363653555355355357553536536536363653555355353553553653565365365365355535353553553643653653653653553553535335553355333553335533555555666665355353355355535333336335636363633353636363653555355355355743536536536365365355535534355355365365365363653555355335535536536536536365355353535355353355555566666535535335355535353553353355553533435533354576535445454545754445457575454545457445477577741222211'
WORDS = [0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009, 0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b,
    0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]
h = lambda n: f'{n:#x}'
BASE, LIBC, STACK, FS = 0x555555554000, 0x7ffff7000000, 0x7fffffffd000, 0x7ffff6ff0000
CODE, RO, GOT = 0x1000, 0x2000, 0x3000; memcpy = LIBC + 0x40; ret = BASE + 0x1f00; rsp = STACK + 0xe08; state = STACK + 0xf00
rc = b''.join(w.to_bytes(8, 'little') for w in WORDS)

mem = [bytes(4096)]

def stop(i, id, after, at, pc, sp, lanes):
    """The code and the library are pages of zeros here, and are no data memory."""
    st = bytearray(4096); st[0xe08:0xe10] = ret.to_bytes(8, 'little'); st[0xf00:0xf00 + 200] = lanes
    pages = [(BASE + CODE, 'r-xp', 'wave0.elf', b''), (BASE + RO, 'r--p', 'wave0.elf', rc), (BASE + GOT, 'r--p', 'wave0.elf', memcpy.to_bytes(8, 'little')), (FS - 4096, '---p', '', None),
        (FS, 'rw-p', '', FS.to_bytes(8, 'little')), (LIBC, 'r-xp', 'libc.so.6', b''), (STACK, 'rw-p', '[stack]', bytes(st))]
    num, regions = [], []
    for a, p, n, b in pages:
        regions.append(dict(start=h(a), end=h(a + 4096), perms=p, name=n, first=None if b is None else h(len(num))))
        if b is not None:
            b = b.ljust(4096, b'\0')
            if b not in mem: mem.append(b)
            num.append(mem.index(b))
    open(f'{D}/pages{i}.bin', 'wb').write(struct.pack(f'<{len(num)}I', *num))
    def thread(t, rip, sp, rdi):
        g = dict.fromkeys('rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15'.split(), '0x0'); g.update(rsp=h(sp), rdi=h(rdi))
        return dict(tid=t, fs_base=h(FS), gs_base='0x0', rip=h(rip), gpr=g, rflags='0x202', mxcsr='0x1f80', zmm=['0x0'] * 32, stack=dict(lo=h(STACK), hi=h(STACK + 4096)))
    open(f'{D}/live{i}.bin', 'wb').write(struct.pack('<2Q', FS + 0x800, 0x40))
    return dict(id=id, after=after, at=at, tid=100, pc=h(pc), threads=[thread(100, pc, sp, state), thread(101, LIBC + 0x80, STACK + 0x100, 0)], pages=f'pages{i}.bin', regions=regions,
        heap=dict(live=f'live{i}.bin', count=1, how='made up'))

D = sys.argv[1]; os.makedirs(D, exist_ok=True); at = dict(sym=SYM, off='0x0', vaddr=h(CODE), directive=0, nth=1, same_thread=False, ret=False)
back = dict(sym=None, off=None, vaddr=h(ret - BASE), directive=None, nth=1, same_thread=True, ret=True)
json.dump(dict(version=2, trace='made_up', made_up=True, binary_sha256='0' * 64, argv=['none'], base=h(BASE), libs=[dict(name='libc.so.6', path='/none', sha256='0' * 64, base=h(LIBC), df_sites=[dict(addr=h(LIBC + 0x100), op='std'),
    dict(addr=h(LIBC + 0x103), op='cld')])], imports=[dict(sym='memcpy', slot=h(BASE + GOT), addr=h(memcpy)), dict(sym='gnu_get_libc_version', slot=h(BASE + GOT + 8), addr=None)],
    missed=['never'], stops=[stop(0, 'entry', None, at, BASE + CODE, rsp, bytes(200)), stop(1, 'ret<entry', 'entry', back, ret, rsp + 8, b'\1' * 200)]), open(D + '/record.json', 'w'), indent=1)
json.dump(dict(version=1, binary_sha256='0' * 64, functions=[dict(sym=SYM, vaddr=h(CODE), size=h(sum(int(c, 16) for c in SIZES)), sizes=SIZES)], tables=[dict(label=RC, vaddr=h(RO), bytes=rc.hex())], objects=[],
    got=[dict(sym='memcpy', vaddr=h(GOT)), dict(sym='gnu_get_libc_version', vaddr=h(GOT + 8))], tls_index=[], labels=[dict(label='memcpy@GOTPCREL', vaddr=h(GOT))], dtpoff=[]), open(D + '/image.json', 'w'), indent=0)
open(D + '/mem.bin', 'wb').write(b''.join(mem))
