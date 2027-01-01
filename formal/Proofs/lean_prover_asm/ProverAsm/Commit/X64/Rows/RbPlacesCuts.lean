module

public import ProverAsm.Commit.X64.Rows.RebFreeCuts
public import ProverAsm.Commit.X64.Rows.PlacesCuts
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: the cuts of the places (756 to 1815)

The code is that of tag 1's places at other directives and with other registers (`PlacesCuts`): R13 has the places, RBX
`num_ntts`, R15 the sub-blocks. The ghosts are those of `PlacesCuts`, with 70 the address of the sub-blocks, 71 that of the rows built,
72 the number of their words and 73 the address of `IN_TASK`'s byte.
-/

namespace ProverAsm.Commit.X64.Rows.Tag2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the places, each with its target. -/
def jtP : List (Nat × Nat) :=
  [(783, 797), (788, 1035), (794, 801), (796, 1808), (800, 1815), (804, 837), (806, 864), (859, 848), (861, 1815),
    (863, 1808), (877, 872), (878, 1812), (1814, 1808)]

def cutsP : List Nat := [797, 786, 848, 872, 1808, 1815]

/-- The captures on the frame, the vector of the rows built, and the words of the code after them. -/
def capW : List Write :=
  [⟨0, 24, 8, .var 26⟩, ⟨0, 56, 8, .var 70⟩, ⟨0, 64, 8, .var 73⟩, ⟨0, 104, 8, .var 23⟩, ⟨0, 224, 8, .ptr 0 264⟩, ⟨0, 232, 8, .ptr 0 552⟩, ⟨0, 240, 8, .var 22⟩,
    ⟨0, 264, 8, .var 72⟩, ⟨0, 272, 8, .var 71⟩, ⟨0, 280, 8, .var 72⟩, ⟨0, 312, 8, .bin .mul .W64 (.var 21) (.lit 8)⟩,
    ⟨0, 320, 8, .lit 9223372036854775800⟩, ⟨0, 336, 8, .var 22⟩, ⟨0, 344, 8, .ptr 1 0⟩, ⟨0, 352, 8, .var 36⟩,
    ⟨0, 360, 8, .var 22⟩, ⟨0, 368, 8, .var 25⟩, ⟨0, 376, 8, .ptr 0 224⟩, ⟨0, 384, 8, .ptr 2 0⟩, ⟨0, 392, 8, .ptr 0 352⟩,
    ⟨0, 400, 8, .ptr 0 360⟩, ⟨0, 408, 8, .ptr 0 368⟩, ⟨0, 552, 8, .var 37⟩]

/-- After the `malloc` of the places. -/
def pm : Cut2 where
  i := 786
  rs := rs1
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 21), (.rbx, .var 22), (.r15, .var 70), (.rax, .var 24)]
  words := pushW ++ capW ++ [⟨0, 32, 8, .var 9⟩]
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := 1039

/-- The registers that the three loops keep. -/
def placesR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 21), (.rbx, .var 22), (.r14, .var 9), (.r15, .var 70), (.r13, .var 24)]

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
  ret := 1039

/-- 16 words a turn. Ghost 28 is the offset, 29 its end, 30 the words that this loop fills. -/
def p16 : Cut2 := turn 848 16 (.var 28)
  [(.r8, .var 29), (.rcx, .var 30), (.rdx, .lit 1152921504606846976), (.rsi, .var 28)]
  [(.mm0, [.var 31, .var 31, .var 31, .var 31])]

/-- 4 words a turn. Ghost 28 is the words filled, 30 their end. -/
def p4 : Cut2 := turn 872 4 (.bin .mul .W64 (.var 28) (.lit 8)) [(.rcx, .var 30), (.rsi, .var 28)]
  [(.mm0, [.var 27, .var 27, .var 27, .var 27])]

/-- One word a turn. Ghost 28 is the words filled. -/
def p1 : Cut2 := turn 1808 1 (.bin .mul .W64 (.var 28) (.lit 8)) [(.rcx, .var 28)] []

/-- The places are filled. -/
def pd : Cut2 where
  i := 1815
  rs := rs1
  regs := placesR
  words := pushW ++ capW
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := 1039

end

end ProverAsm.Commit.X64.Rows.Tag2
