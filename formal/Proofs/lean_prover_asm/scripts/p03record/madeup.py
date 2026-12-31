#!/usr/bin/env python3
"""madeup.py --elf FILE: a made-up recording of the linked test file, **of no process**. It writes `ProverAsm/P03Rec/MadeUp.lean` (ignored by Git).

It starts nothing. It computes from the file what a loader would leave at a chosen base, with chosen addresses for the imports, the thread's block and the
stack. `MadeUp.lean` has two uses: some recording passes the eleven tests, so their premises are not empty, and each changed recording is refused by
the test that it is about. It is no evidence for a process."""
import argparse, os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H]; sys.dont_write_bytecode = True
from image import Image
from literal import prover_module

ap = argparse.ArgumentParser(); ap.add_argument('--elf', required=True); a = ap.parse_args(); img = Image(open(a.elf, 'rb').read(), True)
down = lambda x: x // 4096 * 4096; up = lambda x: down(x + 4095)
BASE, LIB, FS, STACK = 0x555555554000, 0x7ffff7000000, 0x7ffff6ff0800, 0x7fffffffe000
at = img.symbol('leanvm_prover_prove'); relro = down(next(p['va'] + p['memsz'] for p in img.ph if p['type'] == 0x6474e552)); maps = []
for p in img.loads:
    lo, hi, off = down(p['va']), up(p['va'] + p['filesz']), down(p['off']); f = p['flags']; ends = [(lo, relro, False), (relro, hi, True)] if f & 2 else [(lo, hi, False)]
    maps += [[BASE + x, y - x, 1, off + x - lo, True, w, bool(f & 1), False] for x, y, w in ends if x < y]
    if hi < up(p['va'] + p['memsz']): maps.append([BASE + hi, up(p['va'] + p['memsz']) - hi, 0, 0, True, True, False, False])
maps += [[down(FS) - 4096, 8192, 0, 0, True, True, False, False], [LIB + 4096, 0x100000, 2, 4096, True, False, True, False], [STACK - 0x21000, 0x21000, 0, 0, True, True, False, False]]
words = {o: (BASE + x) % 2**64 for o, y, t, x in img.relas if t == 8}; binds = []
for name, o in img.slots:
    if name in img.objects: words[o] = LIB + 0x200000; continue
    t = next((b[2] for b in binds if b[0] == name), 4096 + 16 * len(binds)); words[o] = LIB + t
    if not any(b[0] == name for b in binds): binds.append([name, 0, t])
t = img.tls; block = img.raw[t['off']:t['off'] + t['filesz']].ljust(img.tls_size, b'\0') + FS.to_bytes(8, 'little'); site = img.call_sites(at)[0]
n = dict(threads=1, base=BASE, backing=1, maps=maps, words=sorted(words.items()), libs=[[2, LIB, [(4096, 0x100000)]]], binds=binds, fs=FS, below=img.tls_size, block=block.hex(),
    pc=BASE + at, rsp=STACK - 0x108, ret=BASE + site + 5, df=False)
o = os.path.dirname(os.path.dirname(H)) + '/ProverAsm/P03Rec'; os.makedirs(o, exist_ok=True)
open(o + '/MadeUp.lean', 'w').write(prover_module(n, img, 'ProverAsm.P03.MadeUp', 'madeUp', '**a made-up recording, of no process** (`madeup.py`)'))
print(f'{len(words)} words, {len(maps)} mappings, {len(binds)} imports, call at {site:#x}')
