module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The opening's checks: the cuts and the walks

From the entry of `open_batch_mixed_whir_stacked` to directive 86. The code pushes six registers, makes its frame of 18008 bytes, and checks the ring claim's offset and end, each claim's end and
the number of claims.

Region 0 is the frame with the return address: 18056 bytes below the entry's RSP. In the body RSP is its start, so `x(%rsp)` is at `x`. The code only reads the other regions:

- 1: the two stack arguments, the 16 bytes above the return address (ghost 18). They are a region of their own, as the address after them may be `2^64`;
- 2: the stack's `Vec` (RDX); 3: the `RingSwitchOpen` (ghost 19); 4: the ring claim (ghost 20);
- 5, in the loop over the claims: the claim (ghost 27).

Ghosts: 21 the number of claims; 22 `q_keccak`'s offset; 23 the length of the ring claim's point; 24 the stack's buffer; 25 its length; 26 the end of `q_keccak`'s block; 28 the bytes of the
claims that are left; 29 the stack's size `2^μ`; 30 the claim's point's length; 31 its offset.
-/

namespace ProverAsm.Whir.X64.OpenBody

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- RSP in the body. -/
abbrev sp : Reg64 × Sym := (.rsp, .ptr 0 0)

/-- The word `v` at `x(%rsp)`. -/
abbrev fw (x : Nat) (v : Sym) : Write := ⟨0, x, 8, v⟩

/-- The return address and the pushed registers. -/
def savedW : List Write :=
  [fw 18056 (.var 16), fw 18048 (.var 7), fw 18040 (.var 15), fw 18032 (.var 14), fw 18024 (.var 13), fw 18016 (.var 12), fw 18008 (.var 1)]

/-- The caller's objects that the checks read. -/
def argW : List Write :=
  [⟨1, 0, 8, .var 21⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨2, 8, 8, .var 24⟩, ⟨2, 16, 8, .var 25⟩, ⟨3, 8, 8, .ptr 4 0⟩, ⟨3, 16, 8, .lit 1⟩, ⟨3, 24, 8, .var 22⟩, ⟨4, 16, 8, .var 23⟩]

/-- The stack arguments are at the code's addresses. -/
def argAl : List (Sym × Nat × Int) := [(.ptr 0 18064, 1, 0), (.ptr 0 18072, 1, 8)]

/-- The regions of the checks. -/
def checkRs : List (Nat × Nat) := [(17, 18064), (18, 16), (3, 24), (19, 32), (20, 48)]

/-- **The entry.** -/
def k0 : Cut2 where
  i := 0
  rs := checkRs
  regs := [(.rsp, .ptr 0 18056), (.rdi, .var 5), (.rsi, .var 4), (.rdx, .ptr 2 0), (.rcx, .var 2), (.r8, .var 8), (.r9, .var 9), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13),
    (.r14, .var 14), (.r15, .var 15)]
  words := fw 18056 (.var 16) :: argW
  aliases := argAl
  born := [0, 1, 2, 3, 4]
  ro := [1, 2, 3, 4]

/-- The words that the code stored before the loop. -/
def loopW : List Write := savedW ++ [fw 256 (.var 2), fw 280 (.var 5), fw 216 (.lit 1), fw 336 (.var 8)] ++ argW

/-- The registers that the loop keeps. -/
def loopR : List (Reg64 × Sym) :=
  [sp, (.rsi, .var 4), (.rax, .var 26), (.rcx, .var 29), (.r12, .var 22), (.r14, .ptr 4 0), (.r15, .ptr 2 0), (.rbx, .var 9), (.r8, .lit 1)]

/-- **The loop over the claims**, a claim left: R9 is its address. -/
def k45 : Cut2 where
  i := 45
  rs := checkRs ++ [(27, 56)]
  regs := loopR ++ [(.r9, .ptr 5 0), (.r11, .var 28)]
  words := loopW ++ [⟨5, 16, 8, .var 30⟩, ⟨5, 24, 8, .var 31⟩]
  aliases := argAl
  born := [0, 1, 2, 3, 4, 5]
  ro := [1, 2, 3, 4, 5]

/-- **The loop's end.** -/
def k45e : Cut2 where
  i := 45
  rs := checkRs
  regs := loopR ++ [(.r11, .lit 0)]
  words := loopW
  aliases := argAl
  born := [0, 1, 2, 3, 4]
  ro := [1, 2, 3, 4]

/-- The places where the walks stop: the loop's head, the end, and the calls of the panics' entries. -/
def checkCuts : List Nat := [45, 86, 3889, 3895]

sym_walk v0 := run code (jumpTable code) checkCuts k0.i k0.S
sym_walk v45 := run code (jumpTable code) checkCuts k45.i k45.S
sym_walk v45e := run code (jumpTable code) checkCuts k45e.i k45e.S

end

end ProverAsm.Whir.X64.OpenBody

#print ProverAsm.Whir.X64.OpenBody.v0
#print ProverAsm.Whir.X64.OpenBody.v0.S0
#print ProverAsm.Whir.X64.OpenBody.v45
#print ProverAsm.Whir.X64.OpenBody.v45e
#print ProverAsm.Whir.X64.OpenBody.v45.S0
#print ProverAsm.Whir.X64.OpenBody.v45e.S0
