module

public import ProverAsm.Contract.Whir.GrindPoly

/-!
# A run of `add_scalar` calls and the challenge after it, at a caller: the contract, for any frame

`ps.add_scalars(message); ps.sample()` with a message of a fixed length: the pinned compiler unrolls the loop, one
call of `ProverState::add_scalar` for each scalar, all of them in the caller's frame, and inlines `sample`: with no
grind's challenge waiting it is a call of `FiatShamirState::duplex` that writes the challenge to a slot of the frame.

`ScalarsSite` holds the numbers of such a fragment, `ScalarsPre` the state before its first call and `ScalarsPost` the
state after its last one.
-/

@[expose] public section

namespace ProverAsm.Contract.ScalarsSite

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.AddScalarSite
open ProverAsm.Statement.Commit.X64 (frameAt frameWord)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Whir.GrindPoly (scalarsBytes)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- **What a register holds** beside a fragment, in terms of the state at the fragment's start: the `ProverState`'s
address, a register's value, the address of the frame's slot `o`, the word in that slot, or `free`'s address. -/
inductive Val where
  | ps
  | own (r : Reg64)
  | frame (o : Nat)
  | slot (o : Nat)
  | free
  deriving DecidableEq

/-- The value, the start's state being `m`. -/
def Val.at [Kraken.Labels] (m : MachineData) (ps : BitVec 64) : Val → BitVec 64
  | .ps => ps
  | .own r => reg m r
  | .frame o => frameAt m o
  | .slot o => BitVec.ofNat 64 (frameWord m o)
  | .free => (Kraken.Labels.label! "free").toBitVec

/-- **A fragment's numbers**, offsets from RSP: the bytes `frame` that it knows, the slot `psSlot` of the
`ProverState`'s address, the challenge's slot `out`, the slots `slots` that it loads registers from; what the
callee-saved registers hold at the start (`start`) and at the end (`final`). -/
structure ScalarsSite where
  frame : Nat
  psSlot : Nat
  out : Nat
  slots : List Nat := []
  start : List (Reg64 × Val)
  final : List (Reg64 × Val)

/-- The fragment's frame as `SiteAt` takes it: it writes the challenge's slot. -/
def ScalarsSite.site (s : ScalarsSite) : Site where
  frame := s.frame
  spill := s.out
  psSlot := s.psSlot
  writes := [(s.out, 24)]
  keep := []

section
variable [Kraken.Labels]

/-- **The state before the first call**: the frame, the stack, the runtime and the `ProverState` (`SiteAt`); the
registers as `start` says; the round constants none of the runtime's; the scalars `xs` in the frame at the offsets `os`.
-/
structure ScalarsPre (s : ScalarsSite) (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (os : List Nat) (xs : List E) (ps : BitVec 64) (m : MachineData) : Prop
    extends SiteAt s.site rt S σ sponge proof openings h ps m where
  regs : ∀ q ∈ s.start, reg m q.1 = q.2.at m ps
  rcOwn : NotOwned σ [(rcAddr, rcSize)]
  scalars : os.length = xs.length ∧ ∀ q ∈ os.zip xs, BytesAt m.dmem (frameAt m q.1) q.2.toBytes

/-- **The state after `duplex`**, the runtime at `σ'`, the proof's header `pv`: the scalars observed and their bytes
appended, the challenge drawn and in its slot; the frame, the stack, the runtime and the `ProverState` as `SiteAt`
again; a byte of data memory that is not the runtime's, not in the proof's old block, not on the stack below RSP, not
the `ProverState`'s and not the challenge's keeps its value, is still not the runtime's and is in no new block; the
other live blocks stay live, the threads and RSP are the same; the registers are as `final` says. -/
structure ScalarsPost (s : ScalarsSite) (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (xs : List E) (ps : BitVec 64) (m : MachineData) (σ' : RtState)
    (pv : VecHdr) (m' : MachineData) : Prop
    extends SiteAt s.site rt S σ' (sampled (xs.foldl observed sponge)).2 (proof ++ scalarsBytes xs) openings
      { h with proof := pv } ps m' where
  rcOwn : NotOwned σ' [(rcAddr, rcSize)]
  drawn : BytesAt m'.dmem (frameAt m s.out) (sampled (xs.foldl observed sponge)).1.toBytes
  byte : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ InRegions (h.proof.block 1) q → ¬ scratch m S q →
    ¬ InRange ps psSize q → ¬ InRange (frameAt m s.out) 24 q →
      m'.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q ∧ ¬ InRegions (pv.block 1) q
  live : ∀ b ∈ σ.live, b ∉ h.proof.block 1 → b ∈ σ'.live ∧ b ∉ pv.block 1
  threads : SameThreads σ σ'
  rsp : rspOf m' = rspOf m
  regs : ∀ q ∈ s.final, reg m' q.1 = q.2.at m ps

end

/-! ## The sites -/

/-- `keccak_gkr::prover::prove_layer` (1098 to 1252): the 47 claims of the layer's slots, from `3800(%rsp)` on, whose
address is in RBX. -/
def layerSlots : ScalarsSite where
  frame := 4928
  psSlot := 592
  out := 2368
  start := [(.rbp, .own .rbp), (.rbx, .frame 3800), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .ps)]
  final := [(.rbp, .own .rbp), (.rbx, .frame 3800), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .ps)]

/-- The offsets of the 47 claims. -/
def layerSlotsAt : List Nat := (List.range 47).map fun j => 3800 + 24 * j

/-- `keccak_gkr::prover::prove_layer` (9030 to 9059): a round's message of three scalars. R14 takes `free`'s address. -/
def layerRound : ScalarsSite where
  frame := 11552
  psSlot := 592
  out := 1760
  start := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .ps)]
  final := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .free),
    (.r15, .ps)]

/-- The offsets of the round's message. -/
def layerRoundAt : List Nat := [11456, 11504, 11528]

/-- `keccak_gkr::prover::prove_layer` (9344 to 9382): the layer's last three claims. -/
def layerLast : ScalarsSite where
  frame := 3080
  psSlot := 592
  out := 1984
  start := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .ps)]
  final := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .ps)]

/-- The offsets of the last three claims. -/
def layerLastAt : List Nat := [3008, 3032, 3056]

/-- `table_sumcheck::prove` (3362 to 3387): a round's message of three scalars. -/
def tableRound : ScalarsSite where
  frame := 1632
  psSlot := 440
  out := 448
  start := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .ps),
    (.r15, .own .r15)]
  final := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .ps),
    (.r15, .own .r15)]

/-- The offsets of the round's message. -/
def tableRoundAt : List Nat := [1536, 1584, 1608]

/-- `leaf::prove_balance` (5835 to 5856): two scalars of the bytecode's shares. The `ProverState`'s address is read from
the frame before each call. -/
def balanceShares : ScalarsSite where
  frame := 2528
  psSlot := 2520
  out := 896
  start := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .own .r15)]
  final := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .own .r15)]

/-- The offsets of the two scalars. -/
def balanceSharesAt : List Nat := [272, 320]

/-- `keccak_gkr::open::open` (1231 to 1254): a round's message of two scalars. R12, R14 and R15 are loaded in
between. -/
def openRound : ScalarsSite where
  frame := 368
  psSlot := 360
  out := 144
  slots := [16, 48]
  start := [(.rbp, .own .rbp), (.rbx, .ps), (.r12, .own .r12), (.r13, .own .r13), (.r14, .frame 304),
    (.r15, .own .r15)]
  final := [(.rbp, .own .rbp), (.rbx, .ps), (.r12, .slot 16), (.r13, .own .r13), (.r14, .frame 144),
    (.r15, .slot 48)]

/-- The offsets of the round's message. -/
def openRoundAt : List Nat := [256, 304]

/-- `keccak_gkr::open::open` (2968 to 2997): a message of two scalars. RBX, RBP, R12 and R15 are loaded in between. -/
def openLast : ScalarsSite where
  frame := 552
  psSlot := 360
  out := 176
  slots := [352, 464, 544]
  start := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .own .r15)]
  final := [(.rbp, .slot 544), (.rbx, .ps), (.r12, .slot 352), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .slot 464)]

/-- The offsets of the message. -/
def openLastAt : List Nat := [256, 304]

/-- `stack_open::open_batch_mixed_whir_stacked` (1631 to 1644): one challenge, no scalar before it. -/
def openingDraw : ScalarsSite where
  frame := 5272
  psSlot := 280
  out := 5248
  start := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .own .r15)]
  final := [(.rbp, .own .rbp), (.rbx, .own .rbx), (.r12, .own .r12), (.r13, .own .r13), (.r14, .own .r14),
    (.r15, .own .r15)]

end ProverAsm.Contract.ScalarsSite

end
