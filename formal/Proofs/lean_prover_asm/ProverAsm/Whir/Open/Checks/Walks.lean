module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The opening's checks: the walks (x86-64)

From the entry to directive 86. The code pushes six registers and makes its frame; it checks that the ring claim's block starts at a multiple of its size and ends in the stack, that the block of each
other claim ends there, that there are no more than 512 claims, and that the slice of the ring claim's block has its start before its end. A check that fails leads to one of two calls of a panic
(3889, 3895).
-/

namespace ProverAsm.Whir.Open.Checks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- **The entry.** Region 1 is the stack's `Vec`, 2 the `RingSwitchOpen`, 3 the ring claim. Ghosts: 18 to 29 the registers RDI, RSI, RDX, RCX, R8, R9, RBX, RBP, R12 to R15; 30 the number of claims, 31 and
32 the starts of regions 2 and 3, 33 the ring claim's block, 34 the number of its point's coordinates. -/
def atE : Cut2 where
  i := 0
  rs := [(17, 18088), (20, 24), (31, 32), (32, 48)]
  regs := [(.rsp, .ptr 0 18064), (.rdi, .var 18), (.rsi, .var 19), (.rdx, .ptr 1 0), (.rcx, .var 21), (.r8, .var 22), (.r9, .var 23), (.rbx, .var 24), (.rbp, .var 25), (.r12, .var 26), (.r13, .var 27),
    (.r14, .var 28), (.r15, .var 29)]
  words := [fw 18064 (.var 30), fw 18072 (.ptr 2 0), ⟨2, 8, 8, .ptr 3 0⟩, ⟨2, 16, 8, .lit 1⟩, ⟨2, 24, 8, .var 33⟩, ⟨3, 16, 8, .var 34⟩]
  ro := [1, 2, 3]

/-- The registers that the loop over the claims keeps: RSI `μ`, RAX the end of the ring claim's block, RCX the stack's size, R12 the block's start, R14 the ring claim, RBX the claims. -/
def loopR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rsi, .var 18), (.rax, .var 19), (.rcx, .var 20), (.r12, .var 21), (.r14, .var 22), (.rbx, .var 24), (.r8, .lit 1)]

/-- **The loop's head with a claim left**, region 1, at R9. Ghosts: 26 the bytes of the claims left, 27 the number of the claim's point's coordinates, 28 its block. -/
def atL : Cut2 where
  i := 45
  rs := [(17, 18088), (25, 56)]
  regs := loopR ++ [(.r15, .var 23), (.r9, .ptr 1 0), (.r11, .var 26)]
  words := [⟨1, 16, 8, .var 27⟩, ⟨1, 24, 8, .var 28⟩]
  ro := [1]

/-- **The loop's head with no claim left.** Region 1 is the stack's `Vec`: 25 its buffer, 26 its length. 27 is the number of claims; 28 to 31 are words that the code keeps in the frame. -/
def atX : Cut2 where
  i := 45
  rs := [(17, 18088), (23, 24)]
  regs := loopR ++ [(.r15, .ptr 1 0), (.r11, .lit 0)]
  words := [⟨1, 8, 8, .var 25⟩, ⟨1, 16, 8, .var 26⟩, fw 216 (.lit 1), fw 256 (.var 28), fw 280 (.var 29), fw 336 (.var 30), fw 18064 (.var 27), fw 18072 (.var 31)]
  ro := [1]

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(25, 1031), (30, 1036), (37, 3879), (47, 57), (54, 45), (56, 3888), (62, 3884), (77, 3891), (82, 1041), (1030, 4490), (1035, 31), (1040, 3888), (3878, 4490), (3883, 3888), (3890, 4490)]

/-- The targets of the jumps on the way: the loop, its end, the panics' places. -/
def cutsE : List Nat := [45, 3889, 3895]
def cutsL : List Nat := [45, 57, 3889, 3895]
def cutsX : List Nat := [86, 3889, 3895]

sym_walk wE := run code jt cutsE atE.i atE.S
sym_walk wL := run code jt cutsL atL.i atL.S
sym_walk wX := run code jt cutsX atX.i atX.S

end

end ProverAsm.Whir.Open.Checks
