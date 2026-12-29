module

public import ProverAsm.Commit.X64.Rows.PlacesCuts

/-!
# `rows` of a codeword that keeps nothing: the cuts of the captures and the sub-blocks' numbers

The code stores the plan on the frame, allocates `subs`, one word for each position, and fills it with `q >> log_sub`:
16 words a turn, then 4 a turn, then one a turn. The regions are those of `PlacesCuts`.

The cuts, with their directives:

- `sm` (101): RAX is `malloc`'s result (ghost 24).
- `s16` (259), `s4` (287), `s1` (297): the heads of the three loops.
- The numbers are all there at 303, with one position or more to compare, or at 307.

Ghosts: 21 the positions, 22 `num_ntts`, 23 the layers left `log_d - deep_start`, 24 the block, 25 `deep_start`, 26 from
the loops on the layers left, masked to a shift count, 28 what the loop counts, 29, 30 its bounds, 32, 33 the addresses
of regions 7 and 8, 36 `log_d`, 38 `start`, 39 the greatest pass, 40 the message's lanes.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the arm's first part, each with its target. -/
def jtS : List (Nat × Nat) :=
  [(12, 892), (18, 63), (20, 79), (97, 130), (102, 1026), (108, 140), (113, 297), (145, 250), (149, 280), (274, 259),
    (277, 307), (279, 297), (293, 287), (295, 307), (302, 297), (306, 344)]

def cutsS : List Nat := [892, 63, 21, 130, 101, 259, 287, 297, 303, 307, 344]

/-- The plan on the frame, and the entry's arguments that the code keeps there. -/
def planW : List Write :=
  [⟨0, 24, 8, .var 40⟩, ⟨0, 40, 8, .var 25⟩, ⟨0, 48, 8, .var 36⟩, ⟨0, 64, 8, .var 39⟩, ⟨0, 72, 8, .var 23⟩,
    ⟨0, 80, 8, .ptr 2 0⟩, ⟨0, 88, 8, .var 38⟩, ⟨0, 328, 8, .var 2⟩, ⟨0, 344, 8, .ptr 1 0⟩]

/-- After the `malloc` of the numbers. -/
def sm : Cut2 where
  i := 101
  rs := rs1
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r12, .var 22), (.rbx, .var 8),
    (.r13, .bin .mul .W64 (.var 21) (.lit 8)), (.r14, .var 9), (.rax, .var 24)]
  words := pushW ++ planW
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := 1030

/-- The registers that the three loops keep. -/
def subsR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r12, .var 22), (.r13, .var 8), (.r14, .var 9), (.r15, .var 24),
    (.rdi, .bin .mul .W64 (.var 21) (.lit 8)), (.r11, .ptr 2 0)]

/-- The head of a loop of `s` words a turn at directive `i`: `e` is the byte offset of its turn. -/
def turnS (i s : Nat) (e : Sym) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) : Cut2 where
  i := i
  rs := rs1 ++ [(32, 8 * s), (33, 8 * s)]
  regs := subsR ++ (.rax, .var 26) :: regs
  vregs := vregs
  words := pushW ++ planW
  dirty := [(0, 0, 608)]
  born := [8]
  labels := labs
  ro := [2, 3, 4, 5, 6, 7]
  aliases := [(.ptr 0 616, 6, 0), (.bin .add .W64 (.var 9) e, 7, 0), (.bin .add .W64 (.var 24) e, 8, 0)]
  ret := 1030

/-- 16 words a turn. Ghost 28 is the offset, 29 its end, 30 the words that this loop fills. -/
def s16 : Cut2 := turnS 259 16 (.var 28)
  [(.rsi, .var 29), (.rcx, .var 30), (.rdx, .lit 1152921504606846976), (.r8, .var 28)]
  [(.mm0, [.var 26]), (.mm1, [.var 26, .var 26, .var 26, .var 26])]

/-- 4 words a turn. Ghost 28 is the words filled, 30 their end. -/
def s4 : Cut2 := turnS 287 4 (.bin .mul .W64 (.var 28) (.lit 8)) [(.rbx, .var 38), (.rcx, .var 30), (.rsi, .var 28)]
  [(.mm0, [.var 26, .var 26, .var 26, .var 26])]

/-- One word a turn. Ghost 28 is the words filled. -/
def s1 : Cut2 := turnS 297 1 (.bin .mul .W64 (.var 28) (.lit 8)) [(.rbx, .var 38), (.rcx, .var 28)] []

/-- The numbers are all there: after the last loop (303) or after the first two (307). -/
def sd (i : Nat) : Cut2 where
  i := i
  rs := rs1
  regs := (.rbx, .var 38) :: subsR
  words := pushW ++ planW
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := 1030

end

end ProverAsm.Commit.X64.Rows
