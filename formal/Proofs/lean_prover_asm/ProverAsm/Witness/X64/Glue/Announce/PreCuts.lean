module

public import ProverAsm.Witness.X64.Glue.Announce.Cuts

/-!
# The announce fragment's prefix: `committed_size`'s sum, its cuts

From the fragment's start (directive 2658) to the chain's start `c0` (2950, `.LBB325_466`), the code sums
`placedWords pl` into R8 over the placements' `Vec` (block ghost 52, length ghost 53): by sixteen in the 32-byte
vector loop `.LBB325_459` (2806) when the length is at least 17, then by four in the vector loop `.LBB325_462`
(2907), then one at a time in `.LBB325_465` (2941), each loop leaving the scalar loop one to four placements.
(`.LBB325_441`, 2678 to 2789, is another function's code that the jumps here do not reach.)

The cuts: `s0` the start; `pA` the sixteen-loop's head, `pB` the four-loop's, `pC` the scalar loop's.

The regions: 0 to 2 as the chain's (`rs0`); 3 to 5 the vector loops' constants `.LCPI325_2` (16 bytes, the
permutation `vmovdqa` reads, 16-aligned), `.LCPI325_3` (the mask `63`) and `.LCPI325_4` (`1`), read-only (ghosts
54 to 56); at a loop's head, 6 the placements the next iteration reads, read-only: 384 bytes at `pA` (ghost 57),
96 at `pB` (61), 24 at `pC` (140, RCX its `variables`, 8 bytes on).

The ghosts at `pA`: R8 the placements left (58), RSI the scalar loop's share (59), RDX the vector loop's (60),
YMM0, YMM4, YMM5 and YMM6 the sixteen partial sums (124 to 139); at `pB`: RSI minus the placements left for it
(62), RDX the vector loop's share (63), YMM0 the four partial sums (124 to 127); at `pC`: RAX the placements left
(141), R8 the sum (142).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The prefix's jumps. -/
def jtP : List (Nat × Nat) :=
  [(2660, 2668), (2664, 2672), (2667, 2933), (2671, 2950), (2674, 2790), (2677, 2891), (2880, 2806), (2890, 2933),
    (2927, 2907), (2949, 2941)]

/-- The writes' ranges: `vpbroadcastq`'s mask at `192(%rsp)`. -/
def limP : List (Nat × Nat × Nat) := [(0, 200, 232)]

/-- The prefix's cuts. -/
def cutsP : List Nat := [2806, 2907, 2941, 2950]

/-- The constants' regions. -/
def labRs : List (Nat × Nat) := [(54, 16), (55, 8), (56, 8)]

/-- The constants' labels. -/
def labsP : List (Label × Nat) := [(".LCPI325_2", 3), (".LCPI325_3", 4), (".LCPI325_4", 5)]

/-- The constants' words: `vpermd`'s indices `0, 6, 4, 0`; `63`; `1`. -/
def labW : List Write :=
  [⟨3, 0, 8, .lit 0x600000000⟩, ⟨3, 8, 8, .lit 4⟩, ⟨4, 0, 8, .lit 63⟩, ⟨5, 0, 8, .lit 1⟩]

/-- The lanes `a`, `a + 1`, `a + 2`, `a + 3`. -/
def lanes4 (a : Nat) : List Sym := vars a 4

/-- **The fragment's start** (2658): RBP the `Program`; the scalars, the public input's and the IV's words, the
public input's address (as a pointer, so that R9 loaded from it is one) and the placements' block and length
in the frame; the constants. -/
def s0 : Cut2 where
  i := 2658
  rs := rs0 ++ labRs
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx)]
  words := inW ++ labW ++ [fw 472 (.ptr 1 0), fw 1976 (.var 52), fw 1984 (.var 53)]
  aliases := [(.var Reg64.rbp.idx, 2, -184)]
  labels := labsP
  bounds := [alignFact 3 16]
  ro := [3, 4, 5]

/-- **The sixteen-loop's head** (2806). -/
def pA : Cut2 where
  i := 2806
  rs := rs0 ++ labRs ++ [(57, 384)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx), (.rax, .var 53), (.rcx, .var 52), (.rdx, .var 60),
    (.rsi, .var 59), (.r8, .var 58), (.r9, .ptr 1 0), (.rdi, .ptr 6 0)]
  vregs := [(.mm0, lanes4 124), (.mm3, [.lit 1, .lit 1, .lit 1, .lit 1]), (.mm4, lanes4 128), (.mm5, lanes4 132),
    (.mm6, lanes4 136)]
  words := inW ++ labW ++ [fw 192 (.lit 63), fw 200 (.lit 63), fw 208 (.lit 63), fw 216 (.lit 63)]
  aliases := [(.var Reg64.rbp.idx, 2, -184)]
  labels := labsP
  bounds := [alignFact 3 16]
  ro := [3, 4, 5, 6]
  dirty := [(0, 200, 232)]

/-- **The four-loop's head** (2907). -/
def pB : Cut2 where
  i := 2907
  rs := rs0 ++ labRs ++ [(61, 96)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx), (.rax, .var 53), (.rcx, .var 52), (.rdx, .var 63),
    (.rsi, .var 62), (.r9, .ptr 1 0), (.rdi, .ptr 6 0)]
  vregs := [(.mm0, lanes4 124), (.mm1, [.lit 0x600000000, .lit 4]), (.mm2, [.lit 63, .lit 63, .lit 63, .lit 63]),
    (.mm3, [.lit 1, .lit 1, .lit 1, .lit 1])]
  words := inW ++ labW
  aliases := [(.var Reg64.rbp.idx, 2, -184)]
  labels := labsP
  bounds := [alignFact 3 16]
  ro := [3, 4, 5, 6]
  dirty := [(0, 200, 232)]

/-- **The scalar loop's head** (2941). -/
def pC : Cut2 where
  i := 2941
  rs := rs0 ++ labRs ++ [(140, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx), (.rax, .var 141), (.rcx, .ptr 6 8), (.rdx, .lit 1),
    (.rsi, .lit 0), (.r8, .var 142), (.r9, .ptr 1 0)]
  words := inW ++ labW
  aliases := [(.var Reg64.rbp.idx, 2, -184)]
  labels := labsP
  bounds := [alignFact 3 16]
  ro := [3, 4, 5, 6]
  dirty := [(0, 200, 232)]

end

end ProverAsm.Witness.X64.Glue.Announce
