module

public import ProverAsm.Contract.Prove.TranscriptAnnounce

/-!
# `add_scalar` inlined into `leaf::prove_balance`: the last claim's site

`prove_bytecode_shares` sends its last scalar with `ps.add_scalar(x)`, inlined (pinned assembly lines 121030 to
121050, directives 5909 to 5925): the scalar's three words are loaded from the address at `56(%rsp)`, spilled at
`272(%rsp)`, `FiatShamirState::observe` is called on the `ProverState` whose address is at `2520(%rsp)` (the last stack
argument), the words are spilled again and `ProverState::send` appends them. This is one of the four out-of-line calls
of `observe` in the pinned code.

`SitePre` and `SitePost` state the fragment.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.AddScalarSite

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- The frame's bytes from RSP that the fragment knows: up to the last stack argument. -/
abbrev frameBytes : Nat := 2528

/-- The callee-saved registers the fragment keeps (RBX, R12 and R15 take the scalar's words). -/
def keptRegs : List Reg64 := [.rbp, .r13, .r14]

/-- **The entry state** (5909), with `S` bytes of stack below RSP and the runtime at `σ`: the scalar `x` at `xa`, the
`ProverState` at `ps` with no grind's challenge, the two addresses in the frame; the stack with the frame, the round
constants, the scalar, the `ProverState` and its blocks pairwise apart; the frame and the `ProverState` none of the
runtime's and off its GOT slots. -/
structure SitePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) (xa ps : BitVec 64) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 0
  rtPre : RtPre rt S σ m
  frame : Mapped m.dmem (rspOf m) frameBytes
  own : NotOwned σ [(rspOf m, frameBytes), (ps, psSize)]
  got : GotApart (rspOf m) frameBytes
  gotPs : GotApart ps psSize
  rc : RcAt m.dmem
  argX : WordAt m.dmem (frameAt m 56) 8 xa.toNat
  argPs : WordAt m.dmem (frameAt m 2520) 8 ps.toNat
  xAt : BytesAt m.dmem xa x.toBytes
  psAt : ProverStateAt σ m.dmem ps sponge proof openings h
  ground : sponge.ground = none
  apart : Disjoint ((rspOf m - BitVec.ofNat 64 S, S + frameBytes) :: (rcAddr, rcSize) :: (xa, scalarSize) ::
    (ps, psSize) :: h.blocks)

/-- **The state after `send`** (5925): the scalar observed and its bytes appended to the proof; RSP and `keptRegs` as at
the start; the runtime at some `σ'`, the proof's block the old one or a new one that replaces it among the live blocks,
made of bytes the runtime owned or of the old block; memory changed only on the stack below RSP, in the spill slot, in
the `ProverState`, its old block and the runtime's memory. -/
structure SitePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) (ps : BitVec 64) (m m' : MachineData) (σ' : RtState)
    (pv : VecHdr) : Prop where
  df : m'.df = false
  rsp : rspOf m' = rspOf m
  regs : ∀ r ∈ keptRegs, reg m' r = reg m r
  inv : rt.Inv σ' m'.dmem
  liveApart : LiveApart σ' m'.dmem
  got : GotSlots σ' m'.dmem
  threads : SameThreads σ σ'
  own : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (h.proof.block 1) p
  psAt : ProverStateAt σ' m'.dmem ps (observed sponge x) (proof ++ x.toBytes) openings { h with proof := pv }
  live : LiveSwap σ σ' (h.proof.block 1) (pv.block 1)
  block : pv.block 1 = h.proof.block 1 ∨ ∀ b ∈ pv.block 1, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
    (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions (h.proof.block 1) (b.1 + BitVec.ofNat 64 i)
  kept : KeptOff (fun p ↦ σ.own p ∨ InRegions (h.proof.block 1) p) m.dmem m'.dmem
  same : SameOutside m.dmem m'.dmem fun p ↦ σ.own p ∨ (m.dmem.get? p).isNone ∨ scratch m S p ∨
    InRange (frameAt m 272) scalarSize p ∨ InRange ps psSize p ∨ InRegions (h.proof.block 1) p

end ProverAsm.Contract.Bus.AddScalarSite

end
