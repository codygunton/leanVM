module

public import ProverAsm.Contract.Prove.TranscriptAnnounce

/-!
# `add_scalar` inlined at a caller: the contract, for any frame

`ProverState::add_scalar(x)` observes the scalar and appends its bytes to the proof. Where the pinned compiler inlines
it but keeps `FiatShamirState::observe` and `ProverState::send` as calls, the fragment spills the scalar's three words
in the caller's frame, calls `observe` on the `ProverState` whose address is in the frame, spills the words again and
calls `send`. There are two such fragments with a caller of its own frame: the last scalar of `leaf::prove_balance`
(`Contract.Bus.AddScalarSite`) and the grind's scalar of `whir::recursive_prover_with_prepared_basis`
(`Contract.Whir.AddScalarSite`).

`Site` holds the numbers of a fragment's frame, `SiteAt` the entry state but for where the scalar is, `SitePost` the
state after `send`.
-/

@[expose] public section

namespace ProverAsm.Contract.AddScalarSite

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- **A fragment's frame**, offsets from RSP: the bytes `frame` that it knows, the scalar's spill slot `spill`, the slot
`psSlot` of the `ProverState`'s address, the slots `writes` it writes, and the registers `keep` it keeps. -/
structure Site where
  frame : Nat
  spill : Nat
  psSlot : Nat
  writes : List (Nat × Nat)
  keep : List Reg64

/-- The numbers fit: the spill slot is written, the written slots are in the frame and off the address's slot, and the
registers kept are callee-saved. -/
structure Site.Ok (s : Site) : Prop where
  spill : (s.spill, 24) ∈ s.writes
  writes : ∀ w ∈ s.writes, w.1 + w.2 ≤ s.frame
  psSlot : s.psSlot + 8 ≤ s.frame
  off : ∀ w ∈ s.writes, w.1 + w.2 ≤ s.psSlot ∨ s.psSlot + 8 ≤ w.1
  keep : ∀ r ∈ s.keep, calleeSaved r = true

/-- **The entry state**, with `S` bytes of stack below RSP and the runtime at `σ`: the `ProverState` at `ps` with no
grind's challenge, its address in the frame; the stack with the frame, the round constants, the `ProverState` and its
blocks pairwise apart; the frame and the `ProverState` none of the runtime's and off its GOT slots. -/
structure SiteAt [Kraken.Labels] (s : Site) (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge)
    (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (ps : BitVec 64) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 0
  rtPre : RtPre rt S σ m
  frame : Mapped m.dmem (rspOf m) s.frame
  own : NotOwned σ [(rspOf m, s.frame), (ps, psSize)]
  got : GotApart (rspOf m) s.frame
  gotPs : GotApart ps psSize
  rc : RcAt m.dmem
  argPs : WordAt m.dmem (frameAt m s.psSlot) 8 ps.toNat
  psAt : ProverStateAt σ m.dmem ps sponge proof openings h
  ground : sponge.ground = none
  apart : Disjoint ((rspOf m - BitVec.ofNat 64 S, S + s.frame) :: (rcAddr, rcSize) :: (ps, psSize) :: h.blocks)

/-- **The state after `send`**: the scalar observed and its bytes appended to the proof; RSP and the registers kept as
at the start; the scalar in its spill slot; the runtime at some `σ'`, the proof's block the old one or a new one that
replaces it among the live blocks, made of bytes the runtime owned or of the old block; memory changed only on the stack
below RSP, in the written slots, in the `ProverState`, its old block and the runtime's memory. -/
structure SitePost [Kraken.Labels] (s : Site) (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge)
    (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (x : E) (ps : BitVec 64) (m m' : MachineData)
    (σ' : RtState) (pv : VecHdr) : Prop where
  df : m'.df = false
  rsp : rspOf m' = rspOf m
  regs : ∀ r ∈ s.keep, reg m' r = reg m r
  inv : rt.Inv σ' m'.dmem
  liveApart : LiveApart σ' m'.dmem
  got : GotSlots σ' m'.dmem
  threads : SameThreads σ σ'
  own : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (h.proof.block 1) p
  psAt : ProverStateAt σ' m'.dmem ps (observed sponge x) (proof ++ x.toBytes) openings { h with proof := pv }
  live : LiveSwap σ σ' (h.proof.block 1) (pv.block 1)
  block : pv.block 1 = h.proof.block 1 ∨ ∀ b ∈ pv.block 1, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
    (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions (h.proof.block 1) (b.1 + BitVec.ofNat 64 i)
  spilled : BytesAt m'.dmem (frameAt m s.spill) x.toBytes
  kept : KeptOff (fun p ↦ σ.own p ∨ InRegions (h.proof.block 1) p) m.dmem m'.dmem
  same : SameOutside m.dmem m'.dmem fun p ↦ σ.own p ∨ (m.dmem.get? p).isNone ∨ scratch m S p ∨
    (∃ w ∈ s.writes, InRange (frameAt m w.1) w.2 p) ∨ InRange ps psSize p ∨ InRegions (h.proof.block 1) p

end ProverAsm.Contract.AddScalarSite

end
