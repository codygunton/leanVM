module

public import ProverAsm.Bus.X64.Sort.QsK.Shapes
public import ProverAsm.Bus.X64.Sort.Qs.Shrink

/-!
# `quicksort<(usize, usize)>`'s small sort: its cuts

Below `33` elements the quicksort sorts `v` (RBX, ghost 20) of `n` elements (R14, ghost 21) as
`small_sort_general` does, inlined: `h = n / 2` (R12); the halves presorted into the scratch, `16(%rsp)` on (from
`16` elements by two `sort8_stable` calls, from `8` by two inlined `sort4_stable`s, else their first element), each
extended by `insert_tail`, then `bidirectional_merge` of the scratch's halves into `v`.

The scratch lies in the quicksort's frame, at addresses the code computes from an index. So after the calls the cuts
see the frame as its top `48` bytes only (the pushes, region 0 at ghost 17; RSP at `-792`, `Qs.AtQ.shrink`); the
rest is the stack below the frame, where each part of the scratch a cut uses is a born region at a ghost, placed by
aliases (as `SmallP`'s). `v`'s elements are born regions of the slice, read only.

The cuts, with their directives:
- `c26` (26), `c34` (34): after the first and the second `sort8_stable`, the whole frame;
- `t530`, `tLp`, `tRp`: the frame only, at `530`, `542`, `594`, from which `Qs.AtQ.shrink` gives the cuts `s2`, `lp`,
    `rp`
  their frame;
- `s2` (530): below `8` elements, `v[0]` and `v[h]` (regions 1, 2), the scratch's `[0]` and `[h]` (3, 4);
- `lp` (542), `rp` (594): the insertion of the left half, of the right half, from the presorted count `p0` (RCX,
  ghost 30); `h` (ghost 31), `n - h` (RDX, ghost 32);
- `la` (558), `lb` (576), `lz` (548): the left half's step `i` (RDI, ghost 22; RAX `16 i`, ghost 29): the head, `v[i]`
  (region 1) and the scratch's `[i - 1, i + 1)` (region 2); the inner loop's hole at `p - 1` (R10 `16 p`, ghost 25),
  the scratch's `[p - 2, p + 1)` (region 1), `tmp` (R8, R9, ghosts 26, 27); the hole at `0`, the scratch's `[0]`;
- `ra` (616), `rb` (634), `rz` (606): the same for the right half, its step `i` in RCX (ghost 22), RDI `16 i` (29),
  `v + 16 h` (RSI, ghost 33), the scratch's `[h]` (RAX, ghost 34);
- `mg` (680): `bidirectional_merge`'s loop: the left run's front (RDX, ghost 36) and back (RCX, 39), the right run's
  front (RAX, 35) and back (RSI, 38) (regions 1 to 4, read only), the output's front (RDI, 37) and back (R8, 40)
  (regions 5, 6), the steps left (R12, 41);
- `od` (711): after the loop, the fronts (regions 1, 2), the output's front (region 3);
- `s8` (357): from `8` elements, `v[0, 4)`, `v[h, h + 4)` (regions 1, 2), the scratch's `[0, 4)` and `[h, h + 4)`
  (3, 4); `q1` (418), `q2` (501): the inlined `sort4_stable`s before their fifth comparisons, their picks regions of
  their own at ghosts (as `SmallP`'s), the nested `cmov`s' choices then a ghost's value;
- `panicI` (754): `panic_on_ord_violation`'s call; the facts rule it out.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Sort.Qs

@[expose] public section

/-- The frame's top: its `48` bytes below the return address. -/
abbrev F' : Nat := 48

/-- How far the frame's top is above its base. -/
abbrev dF : Nat := uu.F - F'

/-- `h = n / 2`. -/
def hS : Sym := .bin .shr .W64 (.var 21) (.lit 1)

/-- `16 x`. -/
def sh4 (x : Sym) : Sym := .bin .shl .W64 x (.lit 4)

/-- RSP, below the frame's top. -/
def rspS : Sym := .ptr 0 (-792)

/-- RSP plus `x`. -/
def spAdd (x : Sym) : Sym := .bin .add .W64 rspS x

/-! ## The whole frame -/

/-- The registers every cut keeps. -/
def keepW : List (Reg64 × Sym) := [rspR, (.rbx, .var 20), (.r14, .var 21)]

/-- After the first `sort8_stable`: `h`, `16 n` (R15); the second returns to `34`. -/
def c26 : Cut2 where
  i := 26
  rs := rs0 uu
  regs := keepW ++ [(.r12, hS), (.r15, sh4 (.var 21))]
  words := pushW uu
  dirty := frD uu
  bounds := bd0 uu
  ret := 34

/-- After the second. -/
def c34 : Cut2 := { c26 with i := 34, ret := 0 }

/-- The insertions' registers: `h`, the presorted count, `n - h`. -/
def insW : List (Reg64 × Sym) := keepW ++ [(.r12, .var 31), (.rcx, .var 30), (.rdx, .var 32)]

/-- The frame only, at `i`, with the registers `regs`. -/
def frOnly (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := rs0 uu
  regs := regs
  words := pushW uu
  dirty := frD uu

def t530 : Cut2 := frOnly 530 (keepW ++ [(.r12, .var 31)])
def tLp : Cut2 := frOnly 542 insW
def tRp : Cut2 := frOnly 594 insW

/-! ## The frame's top -/

/-- A cut of the frame's top at `i`, its registers `regs` as in the whole frame (`shrinkC`). -/
def top (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 := shrinkC (frOnly i regs) dF F'

def lp : Cut2 := top 542 insW
def rp : Cut2 := top 594 insW

/-- The frame's top's base and size. -/
def fr48 : Nat × Nat := (17, F' + 8)

/-- The cut at `530` of the frame's top, from which the edge to `s2` places the scratch. -/
def top530 : Cut2 := top 530 (keepW ++ [(.r12, .var 31)])

/-- Below `8` elements: `v[0]`, `v[h]` (read only), the scratch's `[0]` (16-aligned) and `[h]`. -/
def s2 : Cut2 := { top530 with
  rs := [fr48, (20, 16), (25, 16), (26, 16), (27, 16)]
  born := [1, 2, 3, 4]
  ro := [1, 2]
  bounds := [alignFact 3 16]
  aliases := [(.var 20, 1, 0), (.bin .add .W64 (.var 20) (sh4 (.var 31)), 2, 0), (.ptr 0 (-776), 3, 0),
    (.ptr 0 (-768), 3, 8), (spAdd (sh4 (.var 31)), 4, -16)] }

/-! ## The left half's insertion -/

/-- The left half's: the scratch in RSI (at `24` in the whole frame), `i` in RDI, `16 i` in RAX. -/
def leftW : List (Reg64 × Sym) := insW ++ [(.rsi, .ptr 0 24), (.rdi, .var 22), (.rax, .var 29)]

/-- The head: `v[i]` (region 1), the scratch's `[i - 1, i + 1)` (region 2). -/
def la : Cut2 := { top 558 leftW with
  rs := [fr48, (23, 16), (24, 32)]
  born := [1, 2]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 20) (sh4 (.var 22)), 1, 0), (spAdd (sh4 (.var 22)), 2, 0),
    (spAdd (.var 29), 2, 0)] }

/-- The hole's address, `16 p` less `16`, as the inner loop leaves it. -/
def lbW : Sym := .bin .add .W64 (.lit 16) (spAdd (.bin .add .W64 (.lit (2 ^ 64 - 16)) (.var 25)))

/-- The inner loop, the hole at `p - 1`: the scratch's `[p - 2, p + 1)` (region 1). -/
def lb : Cut2 := { top 576 (leftW ++ [(.r10, .var 25), (.r8, .var 26), (.r9, .var 27)]) with
  rs := [fr48, (24, 48)]
  born := [1]
  aliases := [(spAdd (.var 25), 1, 16), (lbW, 1, 16)] }

/-- The hole at `0`: the scratch's `[0]` (region 1). -/
def lz : Cut2 := { top 548 (leftW ++ [(.r8, .var 26), (.r9, .var 27)]) with
  rs := [fr48, (24, 16)]
  born := [1]
  aliases := [(.ptr 0 (-776), 1, 0), (.ptr 0 (-768), 1, 8)] }

/-! ## The right half's insertion -/

/-- The right half's: `i` in RCX, `16 i` in RDI, `v + 16 h` in RSI, the scratch's `[h]` in RAX. -/
def rightW : List (Reg64 × Sym) :=
  keepW ++ [(.r12, .var 31), (.rcx, .var 22), (.rdx, .var 32), (.rsi, .var 33), (.rax, .var 34), (.rdi, .var 29)]

def ra : Cut2 := { top 616 rightW with
  rs := [fr48, (23, 16), (24, 32)]
  born := [1, 2]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 33) (sh4 (.var 22)), 1, 0), (.bin .add .W64 (.var 34) (sh4 (.var 22)), 2, 16)] }

def rb : Cut2 := { top 634 (rightW ++ [(.r10, .var 25), (.r8, .var 26), (.r9, .var 27)]) with
  rs := [fr48, (24, 48)]
  born := [1]
  aliases := [(.bin .add .W64 (.var 34) (.var 25), 1, 32),
    (.bin .add .W64 (.var 34) (.bin .add .W64 (.lit (2 ^ 64 - 16)) (.var 25)), 1, 16)] }

def rz : Cut2 := { top 606 (rightW ++ [(.r8, .var 26), (.r9, .var 27)]) with
  rs := [fr48, (24, 16)]
  born := [1]
  aliases := [(.var 34, 1, 0)] }

/-! ## The merge -/

def mg : Cut2 := { top 680 (keepW ++ [(.r12, .var 41), (.rax, .var 35), (.rdx, .var 36), (.rdi, .var 37),
    (.rsi, .var 38), (.rcx, .var 39), (.r8, .var 40)]) with
  rs := [fr48, (36, 16), (35, 16), (39, 16), (38, 16), (37, 16), (40, 16)]
  born := [1, 2, 3, 4, 5, 6]
  ro := [1, 2, 3, 4]
  aliases := [(.var 36, 1, 0), (.var 35, 2, 0), (.var 39, 3, 0), (.var 38, 4, 0), (.var 37, 5, 0), (.var 40, 6, 0)] }

def od : Cut2 := { top 711 (keepW ++ [(.rax, .var 35), (.rdx, .var 36), (.rdi, .var 37), (.rsi, .var 38),
    (.rcx, .var 39)]) with
  rs := [fr48, (36, 16), (35, 16), (37, 16)]
  born := [1, 2, 3]
  ro := [1, 2]
  aliases := [(.var 36, 1, 0), (.var 35, 2, 0), (.var 37, 3, 0)] }

/-! ## From `8` elements: the inlined `sort4_stable`s -/

def t357 : Cut2 := frOnly 357 (keepW ++ [(.r12, .var 31)])

/-- The cut at `357` of the frame's top, from which the edge to `s8` places the scratch. -/
def top357 : Cut2 := top 357 (keepW ++ [(.r12, .var 31)])

/-- The scratch's words `[0, 4)` at RSP plus a literal: region 3. -/
def spW4 : List (Sym × Nat × Int) :=
  (List.range 8).map fun (j : Nat) => (.ptr 0 (-776 + 8 * (j : Int)), 3, 8 * (j : Int))

/-- From `8` elements: `v[0, 4)`, `v[h, h + 4)` (read only), the scratch's `[0, 4)` (16-aligned) and `[h, h + 4)`. -/
def s8 : Cut2 := { top357 with
  rs := [fr48, (20, 64), (25, 64), (26, 64), (27, 64)]
  born := [1, 2, 3, 4]
  ro := [1, 2]
  bounds := [alignFact 3 16]
  aliases := [(.var 20, 1, 0), (.bin .add .W64 (.var 20) (sh4 (.var 31)), 2, 0)] ++ spW4 ++
    [(spAdd (sh4 (.var 31)), 4, -16)] }

/-- The registers of the cuts in the `sort4_stable`s: `s8`'s, then `x` (ghost `j`) for each `(x, j)`. -/
def pickW (l : List (Reg64 × Nat)) : List (Reg64 × Sym) := s8.regs ++ l.map fun (x, j) => (x, .var j)

/-- A `sort4_stable`'s picks: each an element of `v` (read only) at its ghost. -/
def pickR (l : List Nat) : List (Nat × Nat) := l.map (·, 16)

/-- Their aliases, from region `5`. -/
def pickA (l : List Nat) : List (Sym × Nat × Int) := l.zipIdx.map fun (j, i) => (.var j, i + 5, 0)

/-- The first `sort4_stable` before its fifth comparison: the minimum (RCX, ghost 22), `unknown_left` (RDI, 23),
`unknown_right` (RSI, 24), the maximum (RAX, 28) of `v[0, 4)` (regions 5 to 8). -/
def q1 : Cut2 := { s8 with
  i := 418
  regs := pickW [(.rcx, 22), (.rdi, 23), (.rsi, 24), (.rax, 28)]
  rs := s8.rs ++ pickR [22, 23, 24, 28]
  born := [1, 2, 3, 4, 5, 6, 7, 8]
  ro := [1, 2, 5, 6, 7, 8]
  aliases := s8.aliases ++ pickA [22, 23, 24, 28] }

/-- The second before its fifth comparison: the first's maximum (RAX, ghost 28, region 5), the second's minimum (RDI,
22), `unknown_left` (R10, 23), `unknown_right` (R9, 24), maximum (RSI, 29) (regions 6 to 9); RCX `16 h`. The first's
three below its maximum are in the scratch. -/
def q2 : Cut2 := { s8 with
  i := 501
  regs := pickW [(.rax, 28), (.rdi, 22), (.r10, 23), (.r9, 24), (.rsi, 29)] ++ [(.rcx, sh4 (.var 31))]
  rs := s8.rs ++ pickR [28, 22, 23, 24, 29]
  born := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  ro := [1, 2, 5, 6, 7, 8, 9]
  aliases := s8.aliases ++ pickA [28, 22, 23, 24, 29] }

/-- The panic block, `panic_on_ord_violation`'s call: a cut the facts rule out. -/
def panicI : Nat := 754

/-- The cuts' directives: the quicksort's, then the small sort's. -/
def cutsS : List Nat :=
  cuts uu ++ [c26.i, c34.i, s2.i, lp.i, lz.i, la.i, lb.i, rp.i, rz.i, ra.i, rb.i, mg.i, od.i, panicI, s8.i, q1.i, q2.i]

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
