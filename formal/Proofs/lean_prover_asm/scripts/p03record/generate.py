#!/usr/bin/env python3
"""generate.py --elf FILE --record DIR: writes `ProverAsm/P03Rec/Recording.lean` and `Library.lean` (ignored by Git; the second needs the generated P.02 certificate) from the record of the linked test file that `record.py` made. It starts nothing, and it stops unless the record is the pinned one."""
import argparse, os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H]; sys.dont_write_bytecode = True
from image import Image, die
from literal import library_module, recorded_module
from record import digest, load, numbers

SHA256 = '6bc0a2b2f045b4df062e054ebf38cf7713c0c16aeb8e80aad62ca355ddca208f'   # of the record, `record.digest`
ap = argparse.ArgumentParser(); ap.add_argument('--elf', required=True); ap.add_argument('--record', required=True); a = ap.parse_args()
if (d := digest(a.record)) != SHA256: die(f'the record has the sha256 {d}, not {SHA256}')
img = Image(open(a.elf, 'rb').read(), True); o = os.path.dirname(os.path.dirname(H)) + '/ProverAsm/P03Rec'; os.makedirs(o, exist_ok=True)
n = numbers(load(a.record, img), img)
open(o + '/Recording.lean', 'w').write(recorded_module(n, img, d)); open(o + '/Library.lean', 'w').write(library_module(n, d)); print(f'Recording.lean and Library.lean, from the record {d}')
