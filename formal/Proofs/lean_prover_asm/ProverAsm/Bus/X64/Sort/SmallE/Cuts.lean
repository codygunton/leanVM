module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure03

/-!
# `small_sort_general<(usize, F192)>`'s cuts

`small_sort_general(v, len)` for `transpose_forward_ntt_sparse_ext`'s `nonzeros.sort_unstable_by_key(|&(p, _)| p)`,
as the ingested code `ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03.code`: 32-byte elements,
the key the word at `0`; RDI the slice `v`, RSI its length `n`, RBP `h = n / 2` (`hS`). Six pushes: the frame
(region 0) is the 48 bytes below the return address and it. Below it, 1608 bytes: the locals at RSP (`spS`; `loc`,
region 1 where a cut has them: `tmp`'s last three words at `16`, and for the merge `v`, `32 n` and `n` at `8`, `48`
and `56`), then the scratch from RSP + 64. Both are outer memory: each part a cut uses is a born region at a ghost,
and an alias places each address the code forms in it. An element the code reaches through a pointer it selected
(`cmov`) is a read-only region of its own at a ghost; a 32-byte load at a conditional address forms its lanes'
addresses as sums (`elA`).

The cuts, with their directives:
- `entry` (0): below `2` elements the return;
- `s8` (14): from `8` elements, the two `sort4_stable`s: `v[0..4)` region 1, `v[h..h + 4)` region 2 (ghost 19), the
  scratch's `[0..4)` region 3 (ghost 20), `[h..h + 4)` region 4 (ghost 21);
- `q1` (48): the first `sort4_stable` before its fifth comparison: its minimum, `unknown_left`, `unknown_right` and
  maximum (regions 5 to 8, ghosts 22 to 25);
- `q2` (96): the second's, after the first's are stored: the second's four and the first's maximum (ghosts 26 to 30);
- `s2` (114): below `8` elements, `v[0]` and `v[h]` to the scratch;
- `la` (146), `lb` (166), `lz` (133): `insert_tail` of the left half's element `i` (R9, ghost 32) past the
  presorted `p0` (RDX, ghost 31), RCX `32 i` (ghost 33): the head, `v[i]` (ghost 34) and the scratch's
  `[i - 1, i + 1)` (ghost 35); the inner loop, the hole at `p - 1` (R11 `32 p`, ghost 36; the scratch's
  `[p - 2, p)`), `tmp`'s key R10 (ghost 37) and its other words in the locals (38 to 40); the hole at `0`;
- `ra` (198), `rb` (217), `rz` (185): the same for the right half, `v + 32 h` (R8, ghost 41) into the scratch's
  `[h..)` (RCX, ghost 42), RDX `i`, R9 `32 i`, R14 the hole's `32 p`;
- `mg` (256): `bidirectional_merge`'s loop: the left run's front (RDX, ghost 43) and back (R13, 45), the right
  run's front (RCX, 44) and back (R8, 46), the output's front (R9, 47) and back (R10, 48), RSI the steps left (49);
- `od` (279): after the loop: the fronts (RDX 50, RCX 51), the backs (R13 52, R8 53), the output's front (R9, 54):
  for an odd `n` the last element, then the check that the ends met;
- `panicI` (325): the call of `panic_on_ord_violation`; the facts rule it out.
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The return address and the pushed callee-saved registers. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 13⟩,
    ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The frame. -/
def fr : Nat × Nat := (17, 56)

/-- The frame's dirty bytes. -/
def frD : List (Nat × Nat × Nat) := [(0, 0, 48)]

/-- The entry: the frame's 48 bytes below the return address, the pushes' bytes dirty. -/
def entry : Cut2 := { Cut2.entry 48 [] [] [] with dirty := frD }

/-- RSP: the locals, below the frame. -/
def spS : Sym := .ptr 0 (-1608)

/-- `h = n / 2`. -/
def hS : Sym := .bin .shr .W64 (.var 4) (.lit 1)

/-- The registers every cut of the presort and the insertions keeps: RSP, `v`, `n`, `h`. -/
def keep : List (Reg64 × Sym) := [(.rsp, spS), (.rdi, .var 5), (.rsi, .var 4), (.rbp, hS)]

/-- `x + c`. -/
def addL (x : Sym) (c : Nat) : Sym := .bin .add .W64 x (.lit c)

/-- A comparison's bit, `setb`/`setae` into a zeroed register. -/
def bitS (c : SBool) : Sym := .bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))

/-- `32 b`, a bit's element offset (`shl $5` of the 32-bit register). -/
def o32 (c : SBool) : Sym := .bin .shl .W32 (bitS c) (.lit 5)

/-- The same, the bit moved through a 32-bit register first. -/
def o32t (c : SBool) : Sym := .bin .shl .W32 (.un .trunc .W32 (bitS c)) (.lit 5)

/-- `sort4_stable`'s first comparison in region `r`: `v[1] < v[0]`. -/
def c1 (r : Nat) : SBool := .cmp .ult .W64 (.load r 32 8) (.load r 0 8)

/-- Its second: `v[3] < v[2]`. -/
def c2 (r : Nat) : SBool := .cmp .ult .W64 (.load r 96 8) (.load r 64 8)

/-- `sort4_stable`'s indices: `v[c1]`, `v[!c1]`, `v[2 + c2]` (as `32 c2`), `v[2 + !c2]` (`xor 3`). -/
def bdG (r : Nat) : List (Sym × Nat) :=
  [(o32 (c1 r), 33), (o32 (.not (c1 r)), 33), (o32t (c2 r), 33),
    (.bin .shl .W32 (.bin .xor .W32 (bitS (c2 r)) (.lit 3)) (.lit 5), 97)]

/-- `v + 32 h`, `v[h]`'s address. -/
def vH : Sym := .bin .add .W64 (.var 5) (.bin .shl .W64 hS (.lit 5))

/-- The words from byte `o` of the locals, `n` bytes, in region `r` from `o'`. -/
def spWords (o n r : Nat) (o' : Nat := 0) : List (Sym × Nat × Int) :=
  (List.range (n / 8)).map fun j => (.ptr 0 (-1608 + (o + 8 * j : Nat)), r, ((o' + 8 * j : Nat) : Int))

/-- `rsp + 32 h`: the scratch's `[h]` is `64` past it. -/
def spH : Sym := .bin .add .W64 spS (.bin .shl .W64 hS (.lit 5))

/-- A selected element's aliases: its base and, for a 32-byte load at a conditional address, the sums its lanes
form. -/
def elA (p : Sym) (r : Nat) : List (Sym × Nat × Int) := [(p, r, 0), (addL p 8, r, 8), (addL (addL p 8) 8, r, 16)]

/-- The locals (region 1 where a cut has them): the 64 bytes at RSP. -/
def loc : Nat × Nat := (18, 64)

/-- Their words. -/
def locA : List (Sym × Nat × Int) := spWords 0 64 1

/-- The presort's regions: `v[0..4)`, `v[h..h + 4)` (read only), the scratch's `[0..4)` and `[h..h + 4)`, `k`
elements each. -/
def rsP (k : Nat) : List (Nat × Nat) := [fr, (5, 32 * k), (19, 32 * k), (20, 32 * k), (21, 32 * k)]

/-- Their aliases. -/
def alP (k : Nat) : List (Sym × Nat × Int) := [(.var 5, 1, 0), (vH, 2, 0), (spH, 4, -64)] ++ spWords 64 (32 * k) 3

/-- From `8` elements: `v[0..4)`, `v[h..h + 4)` (read only), the scratch's `[0..4)` and `[h..h + 4)`. -/
def s8 : Cut2 where
  i := 14
  rs := rsP 4
  regs := keep
  words := pushW
  dirty := frD
  born := [3, 4]
  ro := [1, 2]
  bounds := bdG 1 ++ bdG 2
  aliases := alP 4

/-- `sort4_stable` of `v[0..4)` before its fifth comparison: the minimum (RDX), `unknown_left` (R15),
`unknown_right` (R9), the maximum (RCX), each an element of `v[0..4)` (regions 5 to 8, ghosts 22 to 25). -/
def q1 : Cut2 where
  i := 48
  rs := rsP 4 ++ [(22, 32), (23, 32), (24, 32), (25, 32)]
  regs := keep ++ [(.rdx, .var 22), (.r15, .var 23), (.r9, .var 24), (.rcx, .var 25)]
  words := pushW
  dirty := frD
  born := [3, 4]
  ro := [1, 2, 5, 6, 7, 8]
  bounds := bdG 2
  aliases := alP 4 ++ elA (.var 22) 5 ++ elA (.var 23) 6 ++ elA (.var 24) 7 ++ elA (.var 25) 8

/-- `sort4_stable` of `v[h..h + 4)` before its fifth comparison, the first group's three below its maximum in the
scratch: R9, R13, the first group's maximum (RCX), R10, RAX (regions 6 to 10, ghosts 26 to 30); RDX `32 h`. -/
def q2 : Cut2 where
  i := 96
  rs := rsP 4 ++ [loc, (26, 32), (27, 32), (28, 32), (29, 32), (30, 32)]
  regs := keep ++ [(.rdx, .bin .shl .W64 hS (.lit 5)), (.r9, .var 26), (.r13, .var 27), (.rcx, .var 28),
    (.r10, .var 29), (.rax, .var 30)]
  words := pushW
  dirty := frD
  born := [3, 4, 5]
  ro := [1, 2, 6, 7, 8, 9, 10]
  aliases := alP 4 ++ spWords 0 64 5 ++ elA (.var 26) 6 ++ elA (.var 27) 7 ++ elA (.var 28) 8 ++ elA (.var 29) 9 ++
    elA (.var 30) 10

/-- Below `8` elements: `v[0]`, `v[h]`, the scratch's `[0]` and `[h]`. -/
def s2 : Cut2 where
  i := 114
  rs := rsP 1 ++ [loc]
  regs := keep
  words := pushW
  dirty := frD
  born := [3, 4, 5]
  ro := [1, 2]
  aliases := alP 1 ++ spWords 0 64 5

/-! ## The insertions -/

/-- `32 x`, as `shl $5` computes it. -/
def x32 (x : Sym) : Sym := .bin .shl .W64 x (.lit 5)

/-- `x - 32`. -/
def m32 (x : Sym) : Sym := addL x (2 ^ 64 - 32)

/-- The insertions' registers: `n - h`, `h`. -/
def insR : List (Reg64 × Sym) := keep ++ [(.rbx, .bin .sub .W64 (.var 4) hS), (.r15, hS)]

/-- The left half's: the presorted count `p0` (RDX, ghost 31), the scratch (R8), `i` (R9, ghost 32), `32 i` (RCX,
ghost 33). -/
def leftR : List (Reg64 × Sym) :=
  insR ++ [(.rdx, .var 31), (.r8, .ptr 0 (-1544)), (.r9, .var 32), (.rcx, .var 33)]

/-- `tmp`'s words in the locals: its key in R10 (ghost 37), the rest at `16` (ghosts 38 to 40). -/
def tmpW : List Write := pushW ++ [⟨1, 16, 8, .var 38⟩, ⟨1, 24, 8, .var 39⟩, ⟨1, 32, 8, .var 40⟩]

/-- The left half's head of step `i`: `v[i]` (region 2, ghost 34), the scratch's `[i - 1, i + 1)` (region 3, ghost
35). -/
def la : Cut2 where
  i := 146
  rs := [fr, loc, (34, 32), (35, 64)]
  regs := leftR
  words := pushW
  dirty := frD
  born := [1, 3]
  ro := [2]
  bounds := [alignFact 1 16]
  aliases := locA ++ [(.bin .add .W64 (.var 5) (x32 (.var 32)), 2, 0), (.bin .add .W64 (x32 (.var 32)) (.var 5), 2, 0),
    (.bin .add .W64 spS (x32 (.var 32)), 3, -32), (.bin .add .W64 spS (.var 33), 3, -32)]

/-- The left half's inner loop, the hole at `p - 1` (R11 `32 p`, ghost 36): the scratch's `[p - 2, p)` (region 2,
ghost 35). -/
def lb : Cut2 where
  i := 166
  rs := [fr, loc, (35, 64)]
  regs := leftR ++ [(.r11, .var 36), (.r10, .var 37)]
  words := tmpW
  dirty := frD
  born := [1, 2]
  bounds := [alignFact 1 16]
  aliases := locA ++ [(.bin .add .W64 spS (.var 36), 2, 0), (.bin .add .W64 spS (m32 (.var 36)), 2, -32),
    (.bin .add .W64 (.lit 64) (.bin .add .W64 spS (m32 (.var 36))), 2, 32)]

/-- The left half's hole at `0`: the scratch's `[0]` (region 2, ghost 35). -/
def lz : Cut2 where
  i := 133
  rs := [fr, loc, (35, 32)]
  regs := leftR ++ [(.r10, .var 37)]
  words := tmpW
  dirty := frD
  born := [1, 2]
  bounds := [alignFact 1 16]
  aliases := locA ++ spWords 64 32 2

/-- The right half's: `v + 32 h` (R8, ghost 41), the scratch's `[h]` (RCX, ghost 42), `i` (RDX, ghost 32), `32 i`
(R9, ghost 33). -/
def rightR : List (Reg64 × Sym) := insR ++ [(.r8, .var 41), (.rcx, .var 42), (.rdx, .var 32), (.r9, .var 33)]

def ra : Cut2 where
  i := 198
  rs := [fr, loc, (34, 32), (35, 64)]
  regs := rightR
  words := pushW
  dirty := frD
  born := [1, 3]
  ro := [2]
  bounds := [alignFact 1 16]
  aliases := locA ++ [(.bin .add .W64 (.var 41) (x32 (.var 32)), 2, 0),
    (.bin .add .W64 (x32 (.var 32)) (.var 41), 2, 0), (.bin .add .W64 (.var 42) (x32 (.var 32)), 3, 32),
    (.bin .add .W64 (.var 42) (.var 33), 3, 32)]

def rb : Cut2 where
  i := 217
  rs := [fr, loc, (35, 64)]
  regs := rightR ++ [(.r14, .var 36), (.r10, .var 37)]
  words := tmpW
  dirty := frD
  born := [1, 2]
  bounds := [alignFact 1 16]
  aliases := locA ++ [(.bin .add .W64 (.var 42) (.var 36), 2, 64), (.bin .add .W64 (.var 42) (m32 (.var 36)), 2, 32),
    (.bin .add .W64 (m32 (.var 36)) (.var 42), 2, 32)]

def rz : Cut2 where
  i := 185
  rs := [fr, loc, (35, 32)]
  regs := rightR ++ [(.r10, .var 37)]
  words := tmpW
  dirty := frD
  born := [1, 2]
  bounds := [alignFact 1 16]
  aliases := locA ++ [(.var 42, 2, 0)]

/-! ## The merge -/

/-- The merge's locals: `v` at `8`, `32 n` at `48`, `n` at `56`. -/
def mgW : List Write := pushW ++ [⟨1, 8, 8, .var 5⟩, ⟨1, 48, 8, x32 (.var 4)⟩, ⟨1, 56, 8, .var 4⟩]

/-- The merge's loop: the left run's front (RDX, ghost 43) and back (R13, 45), the right run's front (RCX, 44) and
back (R8, 46), each a region of the scratch (2 to 5, born, read only), the output's front (R9, 47) and back (R10,
48) regions 6 and 7 of the slice, RSI the steps left (49). -/
def mg : Cut2 where
  i := 256
  rs := [fr, loc, (43, 32), (44, 32), (45, 32), (46, 32), (47, 32), (48, 32)]
  regs := [(.rsp, spS), (.rdx, .var 43), (.rcx, .var 44), (.r13, .var 45), (.r8, .var 46), (.r9, .var 47),
    (.r10, .var 48), (.rsi, .var 49)]
  words := mgW
  dirty := frD
  born := [1, 2, 3, 4, 5]
  ro := [2, 3, 4, 5]
  aliases := locA ++ [(.var 43, 2, 0), (.var 44, 3, 0), (.var 45, 4, 0), (.var 46, 5, 0), (.var 47, 6, 0),
    (.var 48, 7, 0)]

/-- After the loop: the fronts (regions 2, 3 of the scratch, born, read only), the output's front (region 4, of the
slice); the backs (R13, R8) one element below theirs. -/
def od : Cut2 where
  i := 279
  rs := [fr, loc, (50, 32), (51, 32), (54, 32)]
  regs := [(.rsp, spS), (.rdx, .var 50), (.rcx, .var 51), (.r13, .var 52), (.r8, .var 53), (.r9, .var 54)]
  words := mgW
  dirty := frD
  born := [1, 2, 3]
  ro := [2, 3]
  aliases := locA ++ elA (.var 50) 2 ++ elA (.var 51) 3 ++ [(.var 54, 4, 0)]

/-- The panic block, `panic_on_ord_violation`'s call: a cut the facts rule out. -/
def panicI : Nat := 325

/-- The cuts' directives. -/
def cuts : List Nat := [s8.i, q1.i, q2.i, s2.i, lz.i, la.i, lb.i, rz.i, ra.i, rb.i, mg.i, od.i, panicI]

end

end ProverAsm.Bus.X64.Sort.SmallE
