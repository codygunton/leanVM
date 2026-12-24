module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Cfg.Div
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure03
public import ProverAsm.Model.Sort.Drift

/-!
# `drift::sort` for pairs: the cuts of its one-run path

`core::slice::sort::stable::drift::sort(v, scratch, eager_sort, is_less)` for
`BTreeMap<usize, u64>::from_iter`'s pairs, ordered by their first word, as the ingested code
`ProverX64V3Clmul.Verifier.SortByClosure03.code`. Directive numbers are the code's (`code[i]`), labels
and alignments counted.

On a slice of `3 ≤ len < 4097` pairs whose first words do not descend, the function takes one path:
the division of `len + 2^62 - 1` by `len` (`merge_tree_scale_factor`, ghosts 18 and 19), the good
run's length `min (len - len / 2) 64` (ghost 20), then `find_existing_run`'s non-descending scan over
the whole slice, one sorted run of `len` pairs, its push, the empty run's push, and the return. It reads
the slice and writes only its frame.

The frame (region 0) is the six pushes and 728 bytes of locals below the return address: 776 bytes,
784 with it.

The cuts, with their directives:
- `entry` (0), whose walk stops at the division (19, `divq`; 23, `divl`, never taken);
- `s` (85): the first run's creation, the slice's first two pairs (region 1);
- `a0` (154): the scan's head at the pair `i` (ghost 21), its first word (region 2) at R8 (ghost 22),
  the previous pair's first word in R9 (ghost 23), the first two pairs' first words in R11 and R14 (ghosts 24,
  30);
- `p0` (436): the first push, the run of `len` pairs sorted, encoded `2 len + 1` (ghost 25);
- `t` (69): the scan past the run;
- `p1` (436): the second push, the empty run.

The cuts `refuted` stop the walks on the paths the input rules out: a run too short (92), a
descending start (128), the scan's stop (187) and the reverse (195).
-/

namespace ProverAsm.Bus.X64.LayoutOf.PairSort.Drift

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.Sort.Drift (mgSmallOf depthOf)

@[expose] public section

/-- The entry: the frame. -/
def entry : Cut2 := Cut2.entry 776 [] [] []

/-- `a + b`. -/
def add64 (a b : Sym) : Sym := .bin .add .W64 a b

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 776, 8, .var 16⟩, ⟨0, 768, 8, .var 7⟩, ⟨0, 760, 8, .var 15⟩, ⟨0, 752, 8, .var 14⟩,
    ⟨0, 744, 8, .var 13⟩, ⟨0, 736, 8, .var 12⟩, ⟨0, 728, 8, .var 1⟩]

/-- The locals every cut after the division knows: the scratch, `v`, the good run's length (20),
`len`, the eager flag, `v + 32`, the scale (18), `v - 16`, `v + 16`, the scratch's length. -/
def localW : List Write :=
  [⟨0, 0, 8, .var 3⟩, ⟨0, 8, 8, .var 5⟩, ⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .var 4⟩,
    ⟨0, 60, 4, .un .trunc .W32 (.var 8)⟩, ⟨0, 64, 8, add64 (.var 5) (.lit 32)⟩, ⟨0, 72, 8, .var 18⟩,
    ⟨0, 80, 8, add64 (.lit 18446744073709551600) (.var 5)⟩, ⟨0, 88, 8, add64 (.var 5) (.lit 16)⟩,
    ⟨0, 112, 8, .var 2⟩]

/-- A cut after the division: the frame and the regions `rs`, the words `pushW` and `localW`. -/
def mcut (i : Nat) (regs : List (Reg64 × Sym)) (rs : List (Nat × Nat) := []) (ro : List Nat := [])
    (al : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := (17, 784) :: rs
  regs := (.rsp, .ptr 0 0) :: regs
  words := pushW ++ localW
  dirty := [(0, 0, 776)]
  ro := ro
  aliases := al

/-- `s` (85): the first run's creation: R13 and R9 zero, RBP the empty sorted run, RSI `len`, R12 the
scratch's length, RDX and R8 the scratch; the slice's first two pairs (region 1, read only). -/
def s : Cut2 :=
  mcut 85 [(.rsi, .var 4), (.r13, .lit 0), (.r9, .lit 0), (.rbp, .lit 1), (.r12, .var 2), (.rdx, .var 3),
    (.r8, .var 3)] [(5, 32)] [1] [(.var 5, 1, 0)]

/-- `a0` (154): the scan's head: RAX the pair `i` (21), R8 its first word's address (22, region 2,
read only), R9 the previous pair's first word (23), R11 and R14 the first two pairs' first words (24, 30),
R15 `len`, RDI `v`, RBX, RCX and R13 zero. -/
def a0 : Cut2 :=
  mcut 154 [(.rax, .var 21), (.r8, .var 22), (.r9, .var 23), (.r11, .var 24), (.r14, .var 30),
    (.r15, .var 4), (.rdi, .var 5), (.rbx, .lit 0), (.rcx, .lit 0), (.r13, .lit 0), (.rbp, .lit 1),
    (.rsi, .var 4), (.r12, .var 2), (.rdx, .var 3)] [(5, 32), (22, 8)] [1, 2]
    [(.var 5, 1, 0), (.var 22, 2, 0)]

/-- `p0` (436): the first push: R9 and R13 zero, RBP the empty sorted run, RSI the run (25), RDI its
depth (26). -/
def p0 : Cut2 :=
  mcut 436 [(.r9, .lit 0), (.r13, .lit 0), (.rbp, .lit 1), (.rsi, .var 25), (.rdi, .var 26), (.r12, .var 2),
    (.rdx, .var 3)]

/-- `t` (69): the scan past the run (RSI, 25). -/
def t : Cut2 :=
  mcut 69 [(.r9, .lit 0), (.r13, .lit 0), (.rbp, .lit 1), (.rsi, .var 25), (.r12, .var 2), (.rdx, .var 3)]

/-- `p1` (436): the second push: R13 the scan (27), RBP the run (28), RSI the empty sorted run, R9
one, RDI zero. -/
def p1 : Cut2 :=
  mcut 436 [(.r9, .lit 1), (.r13, .var 27), (.rbp, .var 28), (.rsi, .lit 1), (.rdi, .lit 0),
    (.r12, .var 2), (.rdx, .var 3)]

/-- The cuts on the paths the input rules out. -/
def refuted : List Nat := [92, 128, 187, 195]

/-- The cuts' directives. -/
def cuts : List Nat := [85, 154, 436, 69] ++ refuted

/-! ## The edges' ghosts -/

/-- Into `s`: the good run's length. -/
def σS : List (Nat × Sym) := [(20, mgSmallOf (.var 4))]

/-- Into `a0` from `s`: the scan at the pair 2, its first word's address, the first two pairs' first
words. -/
def σA : List (Nat × Sym) :=
  [(21, .lit 2), (22, add64 (.var 5) (.lit 32)), (23, .load 1 16 8), (24, .load 1 0 8), (30, .load 1 16 8)]

/-- The scan's next pair. -/
def σN : List (Nat × Sym) := [(21, add64 (.var 21) (.lit 1)), (22, add64 (.lit 16) (.var 22)), (23, .load 2 0 8)]

/-- `2 len + 1`: the run of `len` pairs, sorted. -/
def runS : Sym := add64 (.bin .mul .W64 (.var 4) (.lit 2)) (.lit 1)

/-- The scaled midpoints' `xor`, whose leading zeros are the run's depth. -/
def xorS : Sym :=
  .bin .xor .W64 (.bin .mul .W64 (.bin .shr .W64 runS (.lit 1)) (.var 18)) (.bin .mul .W64 (.lit 0) (.var 18))

/-- Into `p0`: the run, its depth. -/
def σP0 : List (Nat × Sym) := [(25, runS), (26, depthOf xorS)]

/-- Into `p1`: the scan past the run, the run. -/
def σP1 : List (Nat × Sym) := [(27, .bin .shr .W64 (.var 25) (.lit 1)), (28, .var 25)]

end

end ProverAsm.Bus.X64.LayoutOf.PairSort.Drift
