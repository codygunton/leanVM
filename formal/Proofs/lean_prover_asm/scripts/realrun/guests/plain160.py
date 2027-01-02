# The trace plain160: the program of plain with 160 iterations. A loop that pops one entry of a stream at its first instruction, a match, a range check, heap and stack.
from snark_lib import *

PICK = [5, 7, 9, 11]


def main():
    acc = HeapBuf(161)
    acc[1] = 1
    for i in mul_range(1, GEN ** 160):
        w = StackBuf(2)
        hint_witness(w, "w")
        assert log(w[0]) < 4
        v = match(log(w[0]), range(0, 4), lambda j: PICK[j])
        acc[i * GEN] = acc[i] * w[1] + v
    p = GEN ** 0
    p[1] = 5
    p[GEN] = 6
    return
