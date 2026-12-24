module

public import Bridge.ProverAsm.Statement.TranscriptTier.SampleVec
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSampleVec
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSampleVec

/-!
# `ProverState::sample_vec`'s cuts and walks (x86-64)

`ProverStateSampleVec.code`: the six pushes and `subq $56, %rsp` (a frame of 112 bytes with the
return slot of its calls), `n` checked below `384307168202282326` (else `capacity_overflow`),
`malloc(24 n)` through its GOT slot when `24 n ≠ 0` (else the dangling pointer `8` and capacity
`0`), the result checked nonzero (else `handle_error(8, 24 n)`), then `n` times: the ground's tag at
`(ps)` cleared, and the ground's challenge copied (tag `1`) or `duplex(tmp, ps)` called (tag `0`),
the challenge stored at the next element; then the `Vec` `(cap, ptr, n)` at `out` and the epilogue.

The regions: 0 the frame, the 120 bytes from 112 below the entry's RSP (ghost 17; the locals
`8(%rsp)` to `48(%rsp)` at 16 to 64, `tmp = 32(%rsp)` at 40, the pushes at 64 to 112, the return
address at 112); 1 `out` (24 bytes at RDI); 2 the transcript's Fiat-Shamir state (240 bytes at
RSI); 3 `malloc`'s GOT slot (read-only); in the loop, 4 the element `buf + 24 i` (born).

The cuts: `entryC` (0), `pC` past the length check (12; `malloc` returns to 22), `mC` after
`malloc` (22), `sC` the loop's setup (35), `hC` the loop's head (57; `duplex` returns to 64), `dC`
after `duplex` (64). The exit (66) is inlined in the walks that reach it.
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Transcript.ProverStateSampleVec

set_option Elab.async false

@[expose] public section

/-- The frame below the entry's RSP: six pushes, 56 bytes of locals, the return slot of a call. -/
abbrev frameSize : Nat := 112

def labs : List (Label × Nat) := gotLabs ["malloc"]

def entryC : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 24), (Reg64.rsi.idx, 240)] labs (gotWords 2 ["malloc"]) 12 [3]

def baseRs : List (Nat × Nat) := [(17, 120), (Reg64.rdi.idx, 24), (Reg64.rsi.idx, 240), (18, 8)]

/-- The return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 112, 8, .var 16⟩, ⟨0, 64, 8, .var Reg64.rbx.idx⟩, ⟨0, 72, 8, .var Reg64.r12.idx⟩,
    ⟨0, 80, 8, .var Reg64.r13.idx⟩, ⟨0, 88, 8, .var Reg64.r14.idx⟩,
    ⟨0, 96, 8, .var Reg64.r15.idx⟩, ⟨0, 104, 8, .var Reg64.rbp.idx⟩]

def nS : Sym := .var Reg64.rdx.idx
def bufS : Sym := .var 21

/-- `24 n`, as the code computes it (`lea (,%rdx,8)`, `lea (%rax,%rax,2)`). -/
def n24S : Sym :=
  .bin .add .W64 (.bin .mul .W64 nS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 nS (.lit 8)) (.lit 2))

def savedRegs : List (Reg64 × Sym) :=
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r ↦ (r, .var r.idx)

/-- Past the length check: the call of `malloc` returns to directive 22. -/
def pC : Cut2 where
  i := 12
  ret := 22
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, nS)] ++ savedRegs
  words := frameWords ++ gotWords 2 ["malloc"]
  dirty := [(0, 0, 112)]
  labels := [(gotLabel "malloc", 3)]
  ro := [3]

/-- After `malloc`: RAX the block (ghost 21). -/
def mC : Cut2 where
  i := 22
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, bufS), (.r12, nS), (.r15, .ptr 2 0), (.r13, n24S),
    (.rbx, .var Reg64.rbx.idx), (.rbp, .var Reg64.rbp.idx), (.r14, .var Reg64.r14.idx)]
  words := frameWords ++ [⟨0, 32, 8, .ptr 1 0⟩] ++ gotWords 2 ["malloc"]
  dirty := [(0, 0, 112)]
  labels := [(gotLabel "malloc", 3)]
  ro := [3]

/-- The locals before the loop: `out` at `24(%rsp)`, the block at `8(%rsp)`, the capacity at
`16(%rsp)`. -/
def localWords : List Write := [⟨0, 32, 8, .ptr 1 0⟩, ⟨0, 16, 8, bufS⟩, ⟨0, 24, 8, nS⟩]

/-- The loop's setup. -/
def sC : Cut2 where
  i := 35
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.r12, nS), (.r15, .ptr 2 0)]
  words := frameWords ++ localWords ++ gotWords 2 ["malloc"]
  dirty := [(0, 0, 112)]
  labels := [(gotLabel "malloc", 3)]
  ro := [3]

/-- The loop's head: RBX the elements left (ghost 28), RAX the ground's tag as last loaded (ghost
31), R14 element `i` (region 4, ghost 30 `= buf + 24 i`, ghost 29 `= 24 i`); `duplex` returns to
directive 64. -/
def hC : Cut2 where
  i := 57
  ret := 64
  rs := baseRs ++ [(30, 24)]
  born := [4]
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 2 0), (.rbp, .ptr 2 8), (.r13, .ptr 0 40), (.r14, .ptr 4 0),
    (.rbx, .var 28), (.r12, nS), (.rax, .var 31)]
  words := frameWords ++ localWords ++ gotWords 2 ["malloc"]
  aliases := [(.bin .add .W64 bufS (.var 29), 4, 0)]
  bounds := [alignFactAt 0 40 16]
  dirty := [(0, 0, 112), (2, 0, 240)]
  labels := [(gotLabel "malloc", 3)]
  ro := [3]

/-- After `duplex`. -/
def dC : Cut2 :=
  { hC with
    i := 64
    ret := 0
    regs := [(.rsp, .ptr 0 8), (.r15, .ptr 2 0), (.rbp, .ptr 2 8), (.r13, .ptr 0 40),
      (.r14, .ptr 4 0), (.rbx, .var 28), (.r12, nS)] }

end

sym_walk wEntry := run code (jumpTable code) [12] entryC.i entryC.S
sym_walk wP := run code (jumpTable code) [35] pC.i pC.S
sym_walk wM := run code (jumpTable code) [35] mC.i mC.S
sym_walk wS := run code (jumpTable code) [57] sC.i sC.S
sym_walk wH := run code (jumpTable code) [57] hC.i hC.S
sym_walk wD := run code (jumpTable code) [57] dC.i dC.S

#print wH.S0
#print wH.S1
#print wH.S2
#print wD.S0
#print wD.S1

end ProverAsm.Transcript.X64Tier.SampleVec
