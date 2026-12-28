module

public import ProverAsm.Commit.X64.Rows.WholeCuts

/-!
# `rows` of a codeword kept before its deep layers: the cuts of the captures and the places

The code stores its captures on the frame, allocates `places`, one word for each position, and fills it with
`q & (2^log_block - 1)`: 16 words a turn, then 4 a turn, then one a turn.

Region 6 is the stack argument in every cut, as in `arg`. A loop's cut has two more regions, the words that the turn
reads (7, in the positions) and writes (8, in the new block, born).

The cuts, with their directives:

- `pm` (53): RAX is `malloc`'s result (ghost 24).
- `p16` (219), `p4` (243), `p1` (1167): the heads of the three loops.
- `pd` (1174): the places are filled.

Ghosts: 21 the positions, 22 `num_ntts`, 23 the layers left `log_d - deep_start`, 24 the places, 25 `deep_start`, 26 the
layers left, masked to a shift count, 27 the mask's complement, 28 what the loop counts, 29, 30 its bounds, 31 the mask,
32, 33 the addresses of regions 7 and 8, 36 `log_d`, 37 the words of a sub-block.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the arm's first part, each with its target. -/
def jtP : List (Nat × Nat) :=
  [(12, 892), (18, 63), (20, 79), (48, 127), (54, 1022), (60, 134), (62, 1167), (129, 1174), (137, 209), (139, 235),
    (230, 219), (232, 1174), (234, 1167), (248, 243), (249, 1171), (1173, 1167)]

def cutsP : List Nat := [892, 63, 79, 53, 127, 219, 243, 1167, 1174]

/-- The regions of every cut of the arm: with the stack argument. -/
def rs1 : List (Nat × Nat) := rs0 ++ [(20, 8)]

/-- The entry with the stack argument, the next callee's return at `r`. -/
def argR (r : Nat) : Cut2 := { arg with ret := r }

/-- The captures on the frame: the closures' environments at 248, 376 and 408 bytes, and what they point to. -/
def capW : List Write :=
  [⟨0, 104, 8, .var 22⟩, ⟨0, 144, 8, .var 23⟩, ⟨0, 240, 8, .var 25⟩, ⟨0, 248, 8, .ptr 3 48⟩, ⟨0, 256, 8, .ptr 0 352⟩,
    ⟨0, 344, 8, .ptr 1 0⟩, ⟨0, 352, 8, .var 37⟩, ⟨0, 360, 8, .var 36⟩, ⟨0, 368, 8, .var 22⟩, ⟨0, 376, 8, .ptr 0 248⟩,
    ⟨0, 384, 8, .ptr 2 0⟩, ⟨0, 392, 8, .ptr 0 360⟩, ⟨0, 400, 8, .ptr 0 368⟩, ⟨0, 408, 8, .ptr 0 240⟩]

/-- After the `malloc` of the places. -/
def pm : Cut2 where
  i := 53
  rs := rs1
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r12, .var 22), (.rbx, .bin .mul .W64 (.var 21) (.lit 8)),
    (.r13, .var 26), (.r14, .var 9), (.rax, .var 24)]
  words := pushW ++ capW
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := 1026

/-- The registers that the three loops keep. -/
def placesR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r12, .var 22), (.r8, .var 26), (.r14, .var 9), (.r15, .var 24)]

/-- The head of a loop of `s` words a turn at directive `i`: `e` is the byte offset of its turn. -/
def turn (i s : Nat) (e : Sym) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) : Cut2 where
  i := i
  rs := rs1 ++ [(32, 8 * s), (33, 8 * s)]
  regs := placesR ++ (.rax, .var 27) :: regs
  vregs := vregs
  words := pushW ++ capW
  dirty := [(0, 0, 608)]
  born := [8]
  labels := labs
  ro := [2, 3, 4, 5, 6, 7]
  aliases := [(.ptr 0 616, 6, 0), (.bin .add .W64 (.var 9) e, 7, 0), (.bin .add .W64 (.var 24) e, 8, 0)]
  ret := 1026

/-- 16 words a turn. Ghost 28 is the offset, 29 its end, 30 the words that this loop fills. -/
def p16 : Cut2 := turn 219 16 (.var 28)
  [(.rbx, .var 29), (.rcx, .var 30), (.rdx, .lit 1152921504606846976), (.rsi, .var 28)]
  [(.mm0, [.var 31, .var 31, .var 31, .var 31])]

/-- 4 words a turn. Ghost 28 is the words filled, 30 their end. -/
def p4 : Cut2 := turn 243 4 (.bin .mul .W64 (.var 28) (.lit 8)) [(.rcx, .var 30), (.rsi, .var 28)]
  [(.mm0, [.var 27, .var 27, .var 27, .var 27])]

/-- One word a turn. Ghost 28 is the words filled. -/
def p1 : Cut2 := turn 1167 1 (.bin .mul .W64 (.var 28) (.lit 8)) [(.rcx, .var 28)] []

/-- The places are filled. -/
def pd : Cut2 where
  i := 1174
  rs := rs1
  regs := placesR
  words := pushW ++ capW
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := 1026

end

end ProverAsm.Commit.X64.Rows
