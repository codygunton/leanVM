# Trace tables: all six tables. A loop of 64 iterations that runs as segments with two threads: each pops one entry of a stream at its first instruction, a match (SET, DEREF, JUMP), a range check,
# a product and a sum (MUL, XOR), and two KECCAK rows.
from snark_lib import *

PICK = [5, 7, 9, 11]


def main():
    acc = HeapBuf(65)
    out = HeapBuf(128)
    acc[1] = 1
    for i in mul_range(1, GEN ** 64):
        w = StackBuf(4)
        hint_witness(w, "w")
        assert log(w[0]) < 4
        v = match(log(w[0]), range(0, 4), lambda j: PICK[j])
        acc[i * GEN] = acc[i] * w[1] + v
        h = StackBuf(2)
        keccak(w[0:2], w[2:4], h)
        keccak(h, w[0:2], out[i * i:i * i + 2])
    p = GEN ** 0
    p[1] = 5
    p[GEN] = 6
    return
