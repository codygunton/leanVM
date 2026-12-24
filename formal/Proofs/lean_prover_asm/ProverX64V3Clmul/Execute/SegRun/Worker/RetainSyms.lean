module

public import Elf.X64.Sym.Exec

/-!
# The segment worker (x86-64): the `retain` loops' symbolic values

The ghosts the `retain` loops' walks give at their edges, named. `Worker.Walks` checks the edges'
ghosts against them (its walks' leaves are checked in their own module); `Worker.RetainBits`
evaluates them. Region 16 (and 17) is an edge's window on the control bytes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **The top bits of the 16 bytes at region `r`** (`VPMOVMSKB` of a group's load): the walks'
`movmskB 16` of its two lanes. -/
def grpMaskS (r : Nat) : Sym := movmskB 16 [.load r 0 8, .load r 8 8]

/-- `group0`'s mask (to `headA`, `headB`): `NOT r32` of the top bits. -/
def notGrpS (r : Nat) : Sym := .un .not .W32 (grpMaskS r)

/-- `groupA`'s and `groupB`'s mask: the top bits with their low 16 complemented
(`XOR r16, -1`). -/
def mergeGrpS (r : Nat) : Sym :=
  .bin .merge .W16 (grpMaskS r) (.bin .xor .W16 (grpMaskS r) (.lit 18446744073709551615))

/-- Ghost 79 from the mask `x` (`headA`/`groupA` to `bucketA`, and B's): `-tzcnt - 4 tzcnt`. -/
def step79S (x : Sym) : Sym :=
  .bin .add .W64 (.un .neg .W64 (.un .ctz .W32 x))
    (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 x)) (.lit 4))

/-- Ghost 77 after a bucket (`bucketA`/`mirA` to `headA`, and B's): `x & (x - 1)` on 32 bits. -/
def blsrS (x : Sym) : Sym := .bin .and .W32 x (.bin .sub .W32 x (.lit 1))

/-- Ghost 88 from the bucket's end `e`: `((ctrl - e) >> 3) · 0xCCCCCCCCCCCCCCCD`. -/
def idxS (e : Sym) : Sym :=
  .bin .mul .W64 (.bin .sar .W64 (.bin .sub .W64 (.var 61) e) (.lit 3))
    (.lit 14757395258967641293)

/-- Ghost 89: `(index - 16) & mask`. -/
def beforeS (e : Sym) : Sym :=
  .bin .and .W64 (.bin .add .W64 (idxS e) (.lit 18446744073709551600)) (.var 62)

/-- The `EMPTY` bytes among the 16 at region `r` (`VPCMPEQB` with all ones, `VPMOVMSKB`). -/
def empS (r : Nat) : Sym :=
  movmskB 16 (cmpeqBLanes 2 [.lit 18446744073709551615, .lit 18446744073709551615]
    [.load r 0 8, .load r 8 8])

/-- `leading_zeros` of the group before's `EMPTY` mask (`LZCNT r16`, merged). -/
def lzS (r : Nat) : Sym := .bin .merge .W16 (empS r) (.un .clz .W16 (empS r))

/-- `trailing_zeros` of the group at the bucket's `EMPTY` mask (`TZCNT` of it with bit 16 set). -/
def tzS (r : Nat) : Sym := .un .ctz .W32 (.bin .or .W32 (empS r) (.lit 65536))

/-- `erase` marks the bucket `EMPTY`: the two runs make less than a group. -/
def keepS (rb ra : Nat) : SBool := .cmp .ult .W16 (.bin .add .W32 (lzS rb) (tzS ra)) (.lit 16)

/-- Ghost 93: `growth_left`, one more if `EMPTY`. -/
def growS (rb ra : Nat) (g : Sym) : Sym := .ite (keepS rb ra) (.bin .add .W64 g (.lit 1)) g

/-- Ghost 92: the byte `erase` writes, `EMPTY` (`0xFF`) or `DELETED` (`0x80`) in the low byte. -/
def ctrlS (rb ra : Nat) : Sym :=
  .bin .merge .W8 (.bin .sub .W32 (.lit 0) (.ite (keepS rb ra) (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .sub .W32 (.lit 0) (.ite (keepS rb ra) (.lit 1) (.lit 0)))
      (.lit 18446744073709551488))

end

end ProverX64V3Clmul.Execute.SegRun.Worker
