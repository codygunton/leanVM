module

public import Elf.X64.Sym.Types

/-!
# The segment worker (x86-64): the `retain` loops' symbolic values

The ghosts the `retain` loops' walks (`Worker.Walks`) give at their edges, named, so that the
walks' checks (`Worker.RetainWalks`) state them and the bit lemmas (`Worker.RetainBits`) evaluate
them. Region 16 (and 17) is the edge's window on the control bytes.

- `grpMaskS r`: `PMOVMSKB` of the 16 bytes at region `r` (bit `i` the top bit of byte `i`);
- `fullMaskS`, `nextMaskS`: ghost 77 at a group's load (`NOT` of the mask, 32-bit; at a next group,
  the mask's complement merged into its low 16 bits);
- `fiveS x`: ghost 79, `-5 ctz(x)`; `blsrS x`: `x & (x - 1)`, 32-bit;
- `idxS b`, `beforeS b`: ghosts 88 and 89 from the bucket's end `b`: `((ctrl - b) >> 3) * 5⁻¹` and
  `(index - 16) & mask`;
- `emptyMaskS r`: the `EMPTY` (`0xFF`) bytes' mask of the group at region `r` (`PCMPEQB` with
  all ones, then `PMOVMSKB`); `runsLtS`: the runs of non-`EMPTY` bytes before and from the bucket
  shorter than a group; `eraseByteS`, `eraseGrowthS`: ghosts 92 and 93.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64

@[expose] public section

/-- Byte `i`'s top bit, at bit `i`, of the 16 bytes whose words `src 0`, `src 8` gives. -/
def topBitS (src : Nat → Sym) (i : Nat) : Sym :=
  .bin .shl .W64 (.bin .shr .W64 (.un (.bytes (i % 8) 1) .W64 (src (8 * (i / 8)))) (.lit 7))
    (.lit i)

/-- The 16 bytes' top bits (`PMOVMSKB`), their words `src 0`, `src 8`. -/
def topBitsS (src : Nat → Sym) : Sym :=
  (List.range' 1 15).foldl (fun s i ↦ .bin .or .W64 s (topBitS src i)) (topBitS src 0)

/-- `PMOVMSKB` of the 16 bytes at region `r`. -/
def grpMaskS (r : Nat) : Sym := topBitsS fun o ↦ .load r o 8

/-- Ghost 77 at the first group's load: `NOT` (32-bit) of its mask. -/
def fullMaskS (r : Nat) : Sym := .un .not .W32 (grpMaskS r)

/-- Ghost 77 at a next group's load: the mask's complement in its low 16 bits. -/
def nextMaskS (r : Nat) : Sym :=
  .bin .merge .W16 (grpMaskS r) (.bin .xor .W16 (grpMaskS r) (.lit 18446744073709551615))

/-- `TZCNT`, 32-bit. -/
def ctzS (x : Sym) : Sym := .un .ctz .W32 x

/-- Ghost 79 at a bucket: `-ctz(x) + 4 (-ctz(x))`, `-5 j`. -/
def fiveS (x : Sym) : Sym :=
  .bin .add .W64 (.un .neg .W64 (ctzS x)) (.bin .mul .W64 (.un .neg .W64 (ctzS x)) (.lit 4))

/-- `BLSR`, 32-bit: the lowest set bit cleared. -/
def blsrS (x : Sym) : Sym := .bin .and .W32 x (.bin .sub .W32 x (.lit 1))

/-- Ghost 88: the bucket's index from its end `b`, `((ctrl - b) >> 3) * 0xCCCCCCCCCCCCCCCD`. -/
def idxS (b : Sym) : Sym :=
  .bin .mul .W64 (.bin .sar .W64 (.bin .sub .W64 (.var 61) b) (.lit 3))
    (.lit 14757395258967641293)

/-- Ghost 89: `(index - 16) & mask`. -/
def beforeS (b : Sym) : Sym :=
  .bin .and .W64 (.bin .add .W64 (idxS b) (.lit 18446744073709551600)) (.var 62)

/-- Byte `k` of the word at offset `o` of region `r`, `0xFF` if it is `EMPTY`, else `0`, at its
place. -/
def emptyByteS (r o k : Nat) : Sym :=
  .bin .shl .W64
    (.ite (.cmp .eq .W64 (.lit 255) (.un (.bytes k 1) .W64 (.load r o 8))) (.lit 255) (.lit 0))
    (.lit (8 * k))

/-- The word at offset `o` of region `r` compared bytewise with `EMPTY` (`PCMPEQB`). -/
def emptyLaneS (r o : Nat) : Sym :=
  (List.range' 1 7).foldl (fun s k ↦ .bin .or .W64 s (emptyByteS r o k)) (emptyByteS r o 0)

/-- The `EMPTY` bytes' mask of the 16 bytes at region `r`. -/
def emptyMaskS (r : Nat) : Sym := topBitsS (emptyLaneS r)

/-- `erase`'s test: the leading non-`EMPTY` run of the group before (region 16) and the trailing
one of the group at the bucket (region 17) make less than a group. -/
def runsLtS : SBool :=
  .cmp .ult .W16
    (.bin .add .W32 (.bin .merge .W16 (emptyMaskS 16) (.un .clz .W16 (emptyMaskS 16)))
      (.un .ctz .W32 (.bin .or .W32 (emptyMaskS 17) (.lit 65536))))
    (.lit 16)

/-- Ghost 92: the control byte `erase` writes, `EMPTY` if `runsLtS`, else `DELETED`. -/
def eraseByteS : Sym :=
  .bin .merge .W8 (.bin .sub .W32 (.lit 0) (.ite runsLtS (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .sub .W32 (.lit 0) (.ite runsLtS (.lit 1) (.lit 0)))
      (.lit 18446744073709551488))

/-- Ghost 93: `growth_left` after `erase`, one more if the byte is `EMPTY`. -/
def eraseGrowthS : Sym := .ite runsLtS (.bin .add .W64 (.var 71) (.lit 1)) (.var 71)

end

end ProverX64V3Clmul.Execute.SegRun.Worker
