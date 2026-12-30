module

public import Elf.X64.Sym.Cfg.Got

/-!
# `rows` of a codeword kept whole: the cuts

`gather_rows`, inlined: the size `positions * num_ntts` (an overflow ends at `capacity_overflow`), one `malloc`, and one
`memcpy` for each position. The vector's capacity is its final length, so the code that grows it does not run.

The frame (region 0) is six pushes, 552 bytes of locals and a callee's return address: 608 bytes below the return
address. Region 1 is the result's 24 bytes at RDI, 2 the table at RSI, 3 the codeword at RDX, 4 and 5 the GOT slots of
`malloc` and `memcpy`. Region 6 is the number of positions, a stack argument, at the entry (`arg`), and the position
that the code reads, in the loop (`lp`). Regions 2 to 6 are read only.

The cuts, with their directives:

- `entry`, `arg` (0). A codeword of another kind goes to 19.
- `siz` (114): the size is not above `isize::MAX`.
- `post` (123): RAX is `malloc`'s result (ghost 24).
- `lp` (165): the head of the loop. `aft` (184): the return of `memcpy`.

Ghosts: 3, 4, 5, 9 the entry's RDX, RSI, RDI, R9; 17 the frame's base; 18, 19 the slots' addresses; 20 the address
of region 6; 21 the positions, 22 `num_ntts`, 23 the vector's words, 24 its buffer, 25, 26 the codeword's words and
their number; 27 the bytes of the positions, 28 the bytes of the positions done, 29 the words done.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the arm, each with its target. -/
def jtW : List (Nat × Nat) :=
  [(12, 892), (18, 63), (20, 79), (77, 114), (120, 150), (124, 1022), (126, 153), (158, 200), (160, 200), (171, 883),
    (173, 879), (177, 190), (188, 165), (189, 200), (199, 178), (208, 2190), (882, 887)]

/-- The cuts' directives, and those where the arm never goes: another kind of codeword, a panic, a growth. -/
def cutsW : List Nat := [19, 892, 114, 150, 123, 165, 184, 190, 879, 883]

/-- The two GOT slots. -/
def syms : List Label := ["malloc", "memcpy"]

/-- The entry: the frame, the result, the table, the codeword, the GOT slots. -/
def entry : Cut2 := Cut2.entry 608 [(5, 24), (4, 48), (3, 72)] (gotLabs syms) (gotWords 3 syms) 79 [2, 3, 4, 5]

/-- The regions of every cut. -/
def rs0 : List (Nat × Nat) := [(17, 616), (5, 24), (4, 48), (3, 72), (18, 8), (19, 8)]

/-- The entry, with the stack argument. -/
def arg : Cut2 := { entry with rs := rs0 ++ [(20, 8)], ro := [2, 3, 4, 5, 6], aliases := [(.ptr 0 616, 6, 0)] }

/-- The pushed callee-saved registers and the return address, in the frame; the GOT slots' words. -/
def pushW : List Write :=
  [⟨0, 608, 8, .var 16⟩, ⟨0, 600, 8, .var 7⟩, ⟨0, 592, 8, .var 15⟩, ⟨0, 584, 8, .var 14⟩, ⟨0, 576, 8, .var 13⟩,
    ⟨0, 568, 8, .var 12⟩, ⟨0, 560, 8, .var 1⟩] ++ gotWords 3 syms

/-- The locals: the positions' address, the codeword's words and their number, the result's address. -/
def localW : List Write := [⟨0, 32, 8, .var 9⟩, ⟨0, 48, 8, .var 25⟩, ⟨0, 16, 8, .var 26⟩, ⟨0, 344, 8, .ptr 1 0⟩]

/-- The vector on the frame: its capacity, its buffer, its length. -/
def vecW : List Write := [⟨0, 376, 8, .var 23⟩, ⟨0, 384, 8, .var 24⟩, ⟨0, 392, 8, .var 29⟩]

def labs : List (Label × Nat) := [(gotLabel "malloc", 4), (gotLabel "memcpy", 5)]

/-- After the test of the size. -/
def siz : Cut2 where
  i := 114
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r14, .var 22), (.r12, .var 23),
    (.rbx, .bin .mul .W64 (.var 23) (.lit 8)), (.rdx, .ptr 3 0)]
  words := pushW ++ [⟨0, 32, 8, .var 9⟩, ⟨0, 344, 8, .ptr 1 0⟩]
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5]
  ret := 123

/-- After `malloc`. -/
def post : Cut2 where
  i := 123
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r14, .var 22), (.r12, .var 23), (.rax, .var 24)]
  words := pushW ++ localW
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5]
  ret := 1026

/-- The registers in the loop. -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 27), (.r14, .var 22), (.r15, .var 24), (.r12, .var 28), (.r13, .var 29)]

/-- The head of the loop, with the position that it reads. -/
def lp : Cut2 where
  i := 165
  rs := rs0 ++ [(20, 8)]
  regs := loopR
  words := pushW ++ localW ++ vecW
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.bin .add .W64 (.var 9) (.var 28), 6, 0)]
  ret := 184

/-- After `memcpy`. -/
def aft : Cut2 where
  i := 184
  rs := rs0
  regs := loopR
  words := pushW ++ localW ++ vecW
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5]
  ret := 184

end

end ProverAsm.Commit.X64.Rows
