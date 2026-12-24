module

public import Elf.X64.Sym.Cfg.At2

/-!
# `cols`' `try_map`: the cuts of a search

`[&str; n]::try_map` with `cols`' closure `|name| col_index(columns, name)` searches the columns once per name:
for name `s`, from column `i = 0`, it compares the column's bytes with the name's up to the shorter length and takes
the first column whose length and bytes are the name's. Each instance (`n` = 3, 4, 5, 9) keeps the names and the
columns found in its own registers and stack slots, but its searches have the same three cuts, built here from the
instance's registers and words:

- `headC` (a search's head at column `i`): the column's record (region 2, read-only) at `columns + 16 · i`;
- `bytesC` (the byte loop at byte `j`): the column's byte `j` (region 2) and the name's (region 3), read-only;
- `testC` (the test of the common prefix `k`).

Every cut has the frame (region 0, `F` bytes below the return address and it) and the result (region 1, the `8 · n`
bytes at RDI); a walk writes only the frame's `F` bytes (`dirty`) until the return, which writes the result. The checks `headOk`, `bytesOk`, `testOk` (decided on each walk) say which way each leaf of a cut's
walk goes, by its conditions, and that it meets the next cut.

Ghosts: 2, 3 the entry's RCX (the columns' count) and RDX (the columns); `20 + 2 s`, `21 + 2 s` name `s`'s bytes and
length; `40 + s` name `s`'s column; 50 the column `i`, 51 its record; 52, 53 the column's bytes and length, 54 the
shorter length, 55 the byte `j`, 56 and 57 the column's and the name's byte `j`; 58 the common prefix.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- Name `s`'s bytes and length. -/
def nameP (s : Nat) : Nat := 20 + 2 * s
def nameL (s : Nat) : Nat := 21 + 2 * s

/-- Column `i`'s record, `columns + 16 · i`. -/
def recAt : Sym := .bin .add .W64 (.var 3) (.bin .shl .W64 (.var 50) (.lit 4))

/-- Byte `j` from `p`. -/
def byteAt (p : Sym) : Sym := .bin .add .W64 p (.var 55)

/-- A search's head at directive `i`: the column's record (region 2). -/
def headC (F n i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := [(17, F + 8), (5, 8 * n), (51, 16)]
  regs := regs
  words := words
  aliases := [(recAt, 2, 0)]
  dirty := [(0, 0, F)]
  ro := [2]

/-- A search's byte loop at directive `i`: the column's byte `j` (region 2) and name `s`'s (region 3). -/
def bytesC (F n i s : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := [(17, F + 8), (5, 8 * n), (56, 1), (57, 1)]
  regs := regs
  words := words
  aliases := [(byteAt (.var 52), 2, 0), (byteAt (.var (nameP s)), 3, 0)]
  dirty := [(0, 0, F)]
  ro := [2, 3]

/-- A search's test at directive `i`. -/
def testC (F n i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := [(17, F + 8), (5, 8 * n)]
  regs := regs
  words := words
  dirty := [(0, 0, F)]

/-- An instance's searches: the frame's size, the names' count, each search's cuts' directives, registers and
words. -/
structure Inst where
  F : Nat
  n : Nat
  hI : Nat → Nat
  bI : Nat → Nat
  tI : Nat → Nat
  zI : Nat → Nat
  hR : Nat → List (Reg64 × Sym)
  bR : Nat → List (Reg64 × Sym)
  tR : Nat → List (Reg64 × Sym)
  zR : Nat → List (Reg64 × Sym)
  hW : Nat → List Write
  bW : Nat → List Write
  tW : Nat → List Write
  zW : Nat → List Write

/-- Search `s`'s head, byte loop and test. -/
def Inst.H (I : Inst) (s : Nat) : Cut2 := headC I.F I.n (I.hI s) (I.hR s) (I.hW s)
def Inst.B (I : Inst) (s : Nat) : Cut2 := bytesC I.F I.n (I.bI s) s (I.bR s) (I.bW s)
def Inst.T (I : Inst) (s : Nat) : Cut2 := testC I.F I.n (I.tI s) (I.tR s) (I.tW s)
def Inst.Z (I : Inst) (s : Nat) : Cut2 := testC I.F I.n (I.zI s) (I.zR s) (I.zW s)

/-! ## The leaves' conditions and edges -/

/-- The shorter of the column's length and name `s`'s. -/
def minS (s : Nat) : Sym :=
  .ite (.cmp .ult .W64 (.load 2 8 8) (.var (nameL s))) (.load 2 8 8) (.var (nameL s))

/-- The head's test: the shorter length is zero. -/
def zMin (s : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (minS s) (minS s)) (.lit 0)

/-- The head to the test: the column's length, the common prefix `0`. -/
def σHT : List (Nat × Sym) := [(53, .load 2 8 8), (58, .lit 0)]

/-- The head to the byte loop: the column's bytes, its length, the shorter length, byte `0` of both. -/
def σHB (s : Nat) : List (Nat × Sym) :=
  [(52, .load 2 0 8), (53, .load 2 8 8), (54, minS s), (55, .lit 0),
    (56, .bin .add .W64 (.load 2 0 8) (.lit 0)), (57, .bin .add .W64 (.var (nameP s)) (.lit 0))]

/-- The bytes differ. -/
def neB : SBool := .not (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 2 0 1)) (.load 3 0 1))

/-- The next byte is not the last. -/
def neJ : SBool := .not (.cmp .eq .W64 (.var 54) (.bin .add .W64 (.var 55) (.lit 1)))

/-- The byte loop to the next byte. -/
def σBB (s : Nat) : List (Nat × Sym) :=
  [(55, .bin .add .W64 (.var 55) (.lit 1)),
    (56, .bin .add .W64 (.var 52) (.bin .add .W64 (.var 55) (.lit 1))),
    (57, .bin .add .W64 (.var (nameP s)) (.bin .add .W64 (.var 55) (.lit 1)))]

/-- The test: the common prefix is the name's length and the column's. -/
def tEq (s : Nat) : SBool :=
  .cmp .eq .W64 (.bin .or .W64 (.bin .xor .W64 (.var 58) (.var (nameL s))) (.bin .xor .W64 (.var 53) (.var 58)))
    (.lit 0)

/-- The next column is not past the last. -/
def neI : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 2))

/-- The test to the next column. -/
def σTN : List (Nat × Sym) :=
  [(50, .bin .add .W64 (.var 50) (.lit 1)),
    (51, .bin .add .W64 (.var 3) (.bin .shl .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.lit 4)))]

/-- The test to the next name's search: name `s`'s column, column `0`. -/
def σTS (s : Nat) : List (Nat × Sym) :=
  [(40 + s, .var 50), (50, .lit 0), (51, .bin .add .W64 (.var 3) (.bin .shl .W64 (.lit 0) (.lit 4)))]

/-- A stop at a stuck directive. -/
def isStuck : Stop → Bool
  | .stuck _ => true
  | _ => false

/-- A condition with its negation taken off. -/
def normC : SBool → Bool → SBool × Bool
  | .not c, b => (c, !b)
  | c, b => (c, b)

/-- A leaf's conditions say `c` is `b` (the branch `je` or `jne`). -/
def hasC (cs : List (SBool × Bool)) (c : SBool) (b : Bool) : Bool := cs.any fun p => normC p.1 p.2 == normC c b

/-- Each leaf of the head's walk: to the test (the shorter length zero) or the byte loop. -/
def headOk (s : Nat) (A Bb Bt : Cut2) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (hasC lf.conds (zMin s) true && lf.stop == .at Bt.i && edgeOk2 σHT A Bt 2 lf.S A.dirty) ||
    (hasC lf.conds (zMin s) false && lf.stop == .at Bb.i && edgeOk2 (σHB s) A Bb 2 lf.S A.dirty)

/-- Each leaf of the byte loop's walk: to the test at a byte that differs (prefix `j`) or after the last (prefix the
shorter length), or the next byte. -/
def bytesOk (s : Nat) (A Bb Bt : Cut2) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (hasC lf.conds neB true && lf.stop == .at Bt.i && edgeOk2 [(58, .var 55)] A Bt 2 lf.S A.dirty) ||
    (hasC lf.conds neB false && hasC lf.conds neJ false && lf.stop == .at Bt.i &&
      edgeOk2 [(58, .var 54)] A Bt 2 lf.S A.dirty) ||
    (hasC lf.conds neB false && hasC lf.conds neJ true && lf.stop == .at Bb.i && edgeOk2 (σBB s) A Bb 2 lf.S A.dirty)

/-- Each leaf of the test's walk: the name found (to the next search `next`, or the return writing the result's `n`
words, the last search's column ghost 50), the next column, or past the last column (stuck: `panic_bounds_check`). -/
def testOk (F n s : Nat) (A Bh Bn : Cut2) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (hasC lf.conds (tEq s) true &&
      (if s + 1 < n then lf.stop == .at Bn.i && edgeOk2 (σTS s) A Bn 2 lf.S A.dirty
       else lf.stop == .ret (.var 16) && exitOk F A.toCut lf.S (.var 16) [(1, 0, 8 * n)] &&
        (List.range n).all fun j =>
          (List.range 8).all fun b => findWrite 1 (8 * j + b) lf.S.mem ==
            some (if j + 1 < n then .var (40 + j) else .var 50, b))) ||
    (hasC lf.conds (tEq s) false && hasC lf.conds neI true && lf.stop == .at Bh.i && edgeOk2 σTN A Bh 2 lf.S A.dirty) ||
    (hasC lf.conds (tEq s) false && hasC lf.conds neI false && isStuck lf.stop)

end

end ProverAsm.Bus.X64.LayoutTables.Cols
