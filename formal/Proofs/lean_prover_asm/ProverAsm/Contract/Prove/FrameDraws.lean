module

public import ProverAsm.Contract.Prove.TranscriptAnnounce
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# Challenges drawn in `cpu::prove_execution`, whose `ProverState` is in its frame: the contract

`prove_execution` holds the `ProverState` by value, in its own frame, so a `ps.sample()` that the pinned compiler
inlines there takes the state's address from RSP: with no grind's challenge waiting it is a call of
`FiatShamirState::duplex` that writes the challenge to another slot of the frame. Where several challenges go to a
buffer, each one is copied from that slot to the buffer before the next call; the buffer's address is in R15.

`DrawsSite` holds the numbers of such a fragment, `DrawsPre` the state at its start, `DrawsRun`
and `DrawsFilled` the state at its end.
-/

@[expose] public section

namespace ProverAsm.Contract.FrameDraws

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (frameAt sampledN)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- **A fragment's numbers**, offsets from RSP: the bytes `frame` that it knows, the `ProverState` at `state`, the
challenge's slot `out`, the words `lits` that it stores besides (offset and value), and the bytes `buf` of the buffer at
R15 (none when the fragment draws one challenge and copies it nowhere). -/
structure DrawsSite where
  frame : Nat
  state : Nat
  out : Nat
  lits : List (Nat × Nat) := []
  buf : Nat := 0

section
variable [Kraken.Labels]

/-- **The state at the start**, with `S` bytes of stack below RSP: the direction flag clear, RSP a multiple of 16, the
stack, the frame and the buffer data memory; the sponge in the frame with no grind's challenge waiting; the round
constants in place; the stack with the frame, the round constants and the buffer pairwise apart. -/
structure DrawsPre (s : DrawsSite) (S : Nat) (sponge : Sponge) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 0
  stack : StackOk m S
  frame : Mapped m.dmem (rspOf m) s.frame
  buffer : Mapped m.dmem (reg m .r15) s.buf
  rc : RcAt m.dmem
  fs : FsAt m.dmem (frameAt m s.state) sponge
  ground : sponge.ground = none
  apart : Disjoint [(rspOf m - BitVec.ofNat 64 S, S + s.frame), (rcAddr, rcSize), (reg m .r15, s.buf)]

/-- The bytes that a fragment writes: the stack below RSP, the sponge's 240 bytes, the challenge's slot, the words
`lits` and the buffer. -/
def DrawsWritten (s : DrawsSite) (S : Nat) (m : MachineData) (p : BitVec 64) : Prop :=
  scratch m S p ∨ InRange (frameAt m s.state) stateSize p ∨ InRange (frameAt m s.out) scalarSize p ∨
    (∃ q ∈ s.lits, InRange (frameAt m q.1) 8 p) ∨ InRange (reg m .r15) s.buf p

/-- **The state after `n` draws**, from the start's `m`: the start's facts again with the sponge after `n` draws; the
last challenge in its slot, the ones before it in the buffer, each at 24 times its index; the words `lits` stored; RSP
and the callee-saved registers as at the start; memory changed only in `DrawsWritten`, all data memory kept. -/
structure DrawsRun (s : DrawsSite) (S : Nat) (sponge : Sponge) (n : Nat) (m m' : MachineData) : Prop where
  site : DrawsPre s S (sampledN sponge n).2 m'
  last : ∀ i, i + 1 = n → BytesAt m'.dmem (frameAt m s.out) ((sampledN sponge n).1.getD i 0).toBytes
  before : ∀ i, i + 1 < n → BytesAt m'.dmem (reg m .r15 + BitVec.ofNat 64 (24 * i))
    ((sampledN sponge n).1.getD i 0).toBytes
  lits : 0 < n → ∀ q ∈ s.lits, WordAt m'.dmem (frameAt m q.1) 8 q.2
  rsp : rspOf m' = rspOf m
  regs : ∀ r, r ∈ [Reg64.rbp, .rbx, .r12, .r13, .r14, .r15] → reg m' r = reg m r
  kept : Kept m.dmem m'.dmem
  same : SameOutside m.dmem m'.dmem (DrawsWritten s S m)

/-- **The state at the end of a fragment that fills the buffer** with `n` challenges: as `DrawsRun`, and the last one in
the buffer too. -/
def DrawsFilled (s : DrawsSite) (S : Nat) (sponge : Sponge) (n : Nat) (m m' : MachineData) : Prop :=
  DrawsRun s S sponge n m m' ∧
    ∀ i < n, BytesAt m'.dmem (reg m .r15 + BitVec.ofNat 64 (24 * i)) ((sampledN sponge n).1.getD i 0).toBytes

end

/-! ## The sites -/

/-- The challenge after `prove_balance` (4854 to 4868), at `928(%rsp)`; `240(%rsp)` and `272(%rsp)` are set too. -/
def afterBalance : DrawsSite where
  frame := 1200
  state := 960
  out := 928
  lits := [(240, 2), (272, 0)]

/-- The challenge before the last point (5423 to 5436), at `928(%rsp)`. -/
def beforePoint : DrawsSite where
  frame := 1200
  state := 960
  out := 928

/-- The point's seven challenges (5447 to 5579), each at `480(%rsp)` and then in the buffer of 168 bytes at R15. -/
def pointDraws : DrawsSite where
  frame := 1200
  state := 960
  out := 480
  buf := 168

end ProverAsm.Contract.FrameDraws

end
