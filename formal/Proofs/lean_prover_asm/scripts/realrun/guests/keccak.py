# Trace 2: a loop of 64 iterations, each pops one entry of a stream at its first instruction and has two KECCAK rows: it runs as segments with two threads or more.
from snark_lib import *


def main():
    out = HeapBuf(128)
    for i in mul_range(1, GEN ** 64):
        w = StackBuf(4)
        hint_witness(w, "w")
        h = StackBuf(2)
        keccak(w[0:2], w[2:4], h)
        keccak(h, w[0:2], out[i * i:i * i + 2])
    p = GEN ** 0
    p[1] = 5
    p[GEN] = 6
    return
