module

public import ProverAsm.Bus.X64.Sort.QsK.Shapes
public import ProverAsm.Bus.X64.Sort.Qs.Shrink

/-!
# `quicksort<Range<usize>>`'s small sort: its cuts

Below `33` elements the quicksort sorts `v` (RBX, ghost 20) of `n` elements (R14, ghost 21) as `small_sort_general`
does, inlined: `h = n / 2` (R12); the halves presorted into the scratch, `32(%rsp)` on (from `16` elements by two
`sort8_stable` calls, from `8` by two inlined `sort4_stable`s at `285`, else their first element), each extended by
`insert_tail`, then `bidirectional_merge` of the scratch's halves into `v`. Ranges compare by their start.

As `quicksort<(usize, usize)>`'s (`QsK.SsUU`), after the calls the cuts see the frame as its top `48` bytes only (RSP
at `-808`, `Qs.AtQ.shrink`), the scratch's parts born regions of the stack below it. The merge spills `v`, `16 n`
and `n` to `8`, `16`, `24(%rsp)`: those `24` bytes are a born region too (ghost 42); the merge's end reads `n`
there, which its cuts' facts state.

The cuts, with their directives:
- `c26` (26), `c34` (34): after the first and the second `sort8_stable`, the whole frame;
- `t285`, `t388`, `tLp`, `tRp`: the frame only, at `285`, `388`, `400`, `442`, from which `Qs.AtQ.shrink` gives the
  cuts `top285`, `top388`, `lp`, `topRp` their frame;
- `s8` (285): from `8` elements, `v[0, 4)`; `q1` (319), `q2` (367): each inlined `sort4_stable` before its fifth
  comparison, the elements its `cmov`s picked read-only regions at ghosts (as `SmallP`'s);
- `s2` (388): below `8` elements, `v[0]` and `v[h]` (regions 1, 2), the scratch's `[0]` and `[h]` (3, 4);
- `lp` (400), `rp` (442): the insertion of the left half, of the right half, from the presorted count `p0` (RCX,
  ghost 30); `h` (ghost 31), `n - h` (RDX, ghost 32); `rp` with the spill (region 1);
- `la` (417), `lb` (430), `lz` (407): the left half's step `i` (RDI, ghost 22; RAX `16 i`, ghost 29): `v[i]`
  (region 1) and the scratch's `[i - 1, i + 1)` (region 2); the inner loop's hole at `q` (R10 `16 q`, ghost 25),
  the scratch's `[q - 2, q + 1)` (region 1), `tmp` (R8 its start, R9 its end, ghosts 26, 27); the hole at `0`;
- `ra` (464), `rb` (476), `rz` (454): the same for the right half, its step `i` in RCX (ghost 22), RDI `16 i` (29),
  `v + 16 h` (RSI, ghost 33), the scratch's `[h]` (RAX, ghost 34), the hole in R11; with the spill (the last
  region);
- `mg` (520): `bidirectional_merge`'s loop: the left run's front (RDX, ghost 36) and back (RCX, 39), the right run's
  front (RAX, 35) and back (RSI, 38) (regions 1 to 4, read only), the output's front (RDI, 37) and back (R8, 40)
  (regions 5, 6), the steps left (R12, 41), the spill (region 7, read only);
- `od` (544): after the loop, the fronts (regions 1, 2), the output's front (region 3), the spill (4, read only);
- `panicI` (589): `panic_on_ord_violation`'s call; the facts rule it out.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Sort.Qs

@[expose] public section

/-- The frame's top: its `48` bytes below the return address. -/
abbrev F' : Nat := 48

/-- How far the frame's top is above its base. -/
abbrev dF : Nat := rng.F - F'

/-- `h = n / 2`. -/
def hS : Sym := .bin .shr .W64 (.var 21) (.lit 1)

/-- `16 x`. -/
def sh4 (x : Sym) : Sym := .bin .shl .W64 x (.lit 4)

/-- RSP, below the frame's top. -/
def rspS : Sym := .ptr 0 (-808)

/-- RSP plus `x`. -/
def spAdd (x : Sym) : Sym := .bin .add .W64 rspS x

/-! ## The whole frame -/

/-- The registers every cut keeps. -/
def keepW : List (Reg64 × Sym) := [rspR, (.rbx, .var 20), (.r14, .var 21)]

/-- After the first `sort8_stable`: `h`, `16 n` (R15); the second returns to `34`. -/
def c26 : Cut2 where
  i := 26
  rs := rs0 rng
  regs := keepW ++ [(.r12, hS), (.r15, sh4 (.var 21))]
  words := pushW rng
  dirty := frD rng
  bounds := bd0 rng
  ret := 34

/-- After the second. -/
def c34 : Cut2 := { c26 with i := 34, ret := 0 }

/-- The insertions' registers: `h`, the presorted count, `n - h`. -/
def insW : List (Reg64 × Sym) := keepW ++ [(.r12, .var 31), (.rcx, .var 30), (.rdx, .var 32)]

/-- The frame only, at `i`, with the registers `regs`. -/
def frOnly (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := rs0 rng
  regs := regs
  words := pushW rng
  dirty := frD rng

def t285 : Cut2 := frOnly 285 (keepW ++ [(.r12, .var 31)])
def t388 : Cut2 := frOnly 388 (keepW ++ [(.r12, .var 31)])
def tLp : Cut2 := frOnly 400 insW
def tRp : Cut2 := frOnly 442 insW

/-! ## The frame's top -/

/-- A cut of the frame's top at `i`, its registers `regs` as in the whole frame (`shrinkC`). -/
def top (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 := shrinkC (frOnly i regs) dF F'

def lp : Cut2 := top 400 insW

/-- The frame's top's base and size. -/
def fr48 : Nat × Nat := (17, F' + 8)

/-- The spill: `8(%rsp)` to `32(%rsp)`, at ghost 42. -/
def spillR : Nat × Nat := (42, 24)

/-- The spill's words' aliases, as region `r`. -/
def spillA (r : Nat) : List (Sym × Nat × Int) := [(.ptr 0 (-800), r, 0), (.ptr 0 (-792), r, 8), (.ptr 0 (-784), r, 16)]

/-- The cut at `388` of the frame's top, from which the edge to `s2` places the scratch. -/
def top388 : Cut2 := top 388 (keepW ++ [(.r12, .var 31)])

/-- Below `8` elements: `v[0]`, `v[h]` (read only), the scratch's `[0]` (16-aligned) and `[h]`. -/
def s2 : Cut2 := { top388 with
  rs := [fr48, (20, 16), (25, 16), (26, 16), (27, 16)]
  born := [1, 2, 3, 4]
  ro := [1, 2]
  bounds := [alignFact 3 16]
  aliases := [(.var 20, 1, 0), (.bin .add .W64 (.var 20) (sh4 (.var 31)), 2, 0), (.ptr 0 (-776), 3, 0),
    (.ptr 0 (-768), 3, 8), (spAdd (sh4 (.var 31)), 4, -32)] }

/-! ## The inlined `sort4_stable`s -/

/-- The cut at `285` of the frame's top, from which the edge to `s8` places `v[0, 4)`. -/
def top285 : Cut2 := top 285 (keepW ++ [(.r12, .var 31)])

/-- From `8` elements: `v[0, 4)` (region 1, read only). -/
def s8 : Cut2 := { top285 with rs := [fr48, (20, 64)], born := [1], ro := [1], aliases := [(.var 20, 1, 0)] }

/-- The aliases of the scratch's words `[0, 4)`, as region `r`. -/
def scrA (r : Nat) : List (Sym × Nat × Int) :=
  (List.range 8).map fun j => (.ptr 0 (-776 + 8 * (j : Int)), r, 8 * (j : Int))

/-- The first `sort4_stable` before its fifth comparison: its minimum (RCX, ghost 33), `unknown_right` (R11, 34),
`unknown_left` (RDI, 35) and maximum (RAX, 36), regions 3 to 6 (read only); `v[h, h + 4)` (region 1, read only), the
scratch's `[0, 4)` (region 2). -/
def q1 : Cut2 := { top 319 (keepW ++ [(.r12, .var 31), (.rcx, .var 33), (.r11, .var 34), (.rdi, .var 35),
    (.rax, .var 36)]) with
  rs := [fr48, (25, 64), (26, 64), (33, 16), (34, 16), (35, 16), (36, 16)]
  born := [1, 2, 3, 4, 5, 6]
  ro := [1, 3, 4, 5, 6]
  bounds := [alignFact 2 16]
  aliases := [(.bin .add .W64 (.var 20) (sh4 (.var 31)), 1, 0)] ++ scrA 2 ++
    [(.var 33, 3, 0), (.var 34, 4, 0), (.var 35, 5, 0), (.var 36, 6, 0)] }

/-- The second before its fifth comparison, the first's minimum and middle two stored: the first's maximum (RAX, ghost
36), the second's minimum (R8, 37), maximum (RDX, 38), `unknown_left` (RDI, 39), `unknown_right` (R13, 40), regions 3
to 7 (read only); the scratch's `[0, 4)` and `[h, h + 4)` (regions 1, 2); RCX `16 h`. -/
def q2 : Cut2 := { top 367 (keepW ++ [(.r12, .var 31), (.rcx, sh4 (.var 31)), (.rax, .var 36), (.r8, .var 37),
    (.rdx, .var 38), (.rdi, .var 39), (.r13, .var 40)]) with
  rs := [fr48, (26, 64), (27, 64), (36, 16), (37, 16), (38, 16), (39, 16), (40, 16)]
  born := [1, 2, 3, 4, 5, 6, 7]
  ro := [3, 4, 5, 6, 7]
  bounds := [alignFact 1 16]
  aliases := scrA 1 ++ [(spAdd (sh4 (.var 31)), 2, -32), (.var 36, 3, 0), (.var 37, 4, 0), (.var 38, 5, 0),
    (.var 39, 6, 0), (.var 40, 7, 0)] }

/-- The cut at `442` of the frame's top, from which the edge to `rp` places the spill. -/
def topRp : Cut2 := top 442 insW

def rp : Cut2 := { topRp with rs := [fr48, spillR], born := [1], aliases := spillA 1 }

/-! ## The left half's insertion -/

/-- The left half's: the scratch in RSI (at `40` in the whole frame), `i` in RDI, `16 i` in RAX. -/
def leftW : List (Reg64 × Sym) := insW ++ [(.rsi, .ptr 0 40), (.rdi, .var 22), (.rax, .var 29)]

/-- The head: `v[i]` (region 1), the scratch's `[i - 1, i + 1)` (region 2). -/
def la : Cut2 := { top 417 leftW with
  rs := [fr48, (23, 16), (24, 32)]
  born := [1, 2]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 20) (sh4 (.var 22)), 1, 0), (spAdd (sh4 (.var 22)), 2, -16),
    (spAdd (.var 29), 2, -16), (.bin .add .W64 (.lit 32) (spAdd (sh4 (.var 22))), 2, 16)] }

/-- The inner loop, the hole at `q`: the scratch's `[q - 2, q + 1)` (region 1). -/
def lb : Cut2 := { top 430 (leftW ++ [(.r10, .var 25), (.r8, .var 26), (.r9, .var 27)]) with
  rs := [fr48, (24, 48)]
  born := [1]
  aliases := [(spAdd (.var 25), 1, 0),
    (.bin .add .W64 (.lit 32) (spAdd (.bin .add .W64 (.var 25) (.lit (2 ^ 64 - 16)))), 1, 16)] }

/-- The hole at `0`: the scratch's `[0]` (region 1). -/
def lz : Cut2 := { top 407 (leftW ++ [(.r8, .var 26), (.r9, .var 27)]) with
  rs := [fr48, (24, 16)]
  born := [1]
  aliases := [(.ptr 0 (-776), 1, 0), (.ptr 0 (-768), 1, 8)] }

/-! ## The right half's insertion -/

/-- The right half's: `i` in RCX, `16 i` in RDI, `v + 16 h` in RSI, the scratch's `[h]` in RAX. -/
def rightW : List (Reg64 × Sym) :=
  keepW ++ [(.r12, .var 31), (.rcx, .var 22), (.rdx, .var 32), (.rsi, .var 33), (.rax, .var 34), (.rdi, .var 29)]

def ra : Cut2 := { top 464 rightW with
  rs := [fr48, (23, 16), (24, 32), spillR]
  born := [1, 2, 3]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 33) (sh4 (.var 22)), 1, 0), (.bin .add .W64 (.var 34) (sh4 (.var 22)), 2, 16)] ++
    spillA 3 }

def rb : Cut2 := { top 476 (rightW ++ [(.r11, .var 25), (.r8, .var 26), (.r9, .var 27)]) with
  rs := [fr48, (24, 48), spillR]
  born := [1, 2]
  aliases := [(.bin .add .W64 (.var 34) (.var 25), 1, 32),
    (.bin .add .W64 (.var 34) (.bin .add .W64 (.var 25) (.lit (2 ^ 64 - 16))), 1, 16)] ++ spillA 2 }

def rz : Cut2 := { top 454 (rightW ++ [(.r8, .var 26), (.r9, .var 27)]) with
  rs := [fr48, (24, 16), spillR]
  born := [1, 2]
  aliases := [(.var 34, 1, 0)] ++ spillA 2 }

/-! ## The merge -/

def mg : Cut2 := { top 520 [rspR, (.r12, .var 41), (.rax, .var 35), (.rdx, .var 36), (.rdi, .var 37),
    (.rsi, .var 38), (.rcx, .var 39), (.r8, .var 40)] with
  rs := [fr48, (36, 16), (35, 16), (39, 16), (38, 16), (37, 16), (40, 16), spillR]
  born := [1, 2, 3, 4, 5, 6, 7]
  ro := [1, 2, 3, 4, 7]
  aliases := [(.var 36, 1, 0), (.var 35, 2, 0), (.var 39, 3, 0), (.var 38, 4, 0), (.var 37, 5, 0), (.var 40, 6, 0)] ++
    spillA 7 }

def od : Cut2 := { top 544 [rspR, (.rax, .var 35), (.rdx, .var 36), (.rdi, .var 37), (.rsi, .var 38),
    (.rcx, .var 39)] with
  rs := [fr48, (36, 16), (35, 16), (37, 16), spillR]
  born := [1, 2, 3, 4]
  ro := [1, 2, 4]
  aliases := [(.var 36, 1, 0), (.var 35, 2, 0), (.var 37, 3, 0)] ++ spillA 4 }

/-- The panic block, `panic_on_ord_violation`'s call: a cut the facts rule out. -/
def panicI : Nat := 589

/-- The cuts' directives: the quicksort's, then the small sort's. -/
def cutsS : List Nat :=
  cuts rng ++ [c26.i, c34.i, s8.i, q1.i, q2.i, s2.i, lp.i, lz.i, la.i, lb.i, rp.i, rz.i, ra.i, rb.i, mg.i, od.i, panicI]

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
