module

public import ProverAsm.Contract.Prove.TranscriptInit
public import ProverAsm.Runtime.X64.ReserveFs

/-!
# `announce_public` inlined into `cpu::prove_execution`: the fragment's contract

After `ProverState::new` (`InitSpec`) `prove_execution` sends the prover's sizes: the memory's log-size, the six tables'
row counts and `log_inv_rate`, each with `ProverState::add_scalar`. rustc inlines the eight calls (pinned assembly lines
103323 to 103586), so the first data that the transcript observes goes through no call of `observe` or of `add_scalar`.
Their callees are `duplex`, before the fifth scalar, and `do_reserve_and_handle`, when the proof's block has fewer than
24 bytes free (always before the first).

`AnnouncePre` and `AnnouncePost` state the fragment; `ProveFrame` is what both this fragment and `ProverState::new`
leave: the enclosing frame, the round constants and the runtime. `StartPre` and `StartPost` state the two fragments
together, from `.LBB325_466` to `commit_keeping`'s start.
-/

@[expose] public section

namespace ProverAsm.Contract.Transcript

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (frameAt frameWord)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-- The scalar of a size: its word, then two zero limbs (`F192::new(n, 0, 0)`). -/
def sizeE (x : BitVec 64) : E := ofK (K.ofLane (UInt64.ofBitVec x))

/-- The sponge after the sizes `xs` are observed, in order. -/
def announced (s : Sponge) (xs : List (BitVec 64)) : Sponge := xs.foldl (fun s x ↦ observed s (sizeE x)) s

/-- The proof's bytes of the sizes `xs`. -/
def announcedBytes (xs : List (BitVec 64)) : List UInt8 := xs.flatMap fun x ↦ (sizeE x).toBytes

/-- The frame's slots of the sizes, in the order they are sent: the memory's log-size, the tables' rows,
`log_inv_rate`. -/
def sizeSlots : List Nat := [2104, 2056, 2064, 2072, 2080, 2088, 2096, 136]

/-- The sizes in the frame at `m`. -/
def sizesOf (m : MachineData) : List (BitVec 64) := sizeSlots.map fun o ↦ BitVec.ofNat 64 (frameWord m o)

/-- **The enclosing frame, the round constants and the runtime**, with `S` bytes of stack below RSP and the runtime at
`σ`: the frame's 2888 bytes and the callees' return slot below it are data memory, none of the runtime's and hold no
byte
of its GOT slots; the round constants are at their label, none of the runtime's, apart from the stack and the frame. -/
structure ProveFrame [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  align : (rspOf m).toNat % 16 = 0
  rtPre : RtPre rt S σ m
  noWrap : NoWrap (rspOf m) 2888
  frame : Mapped m.dmem (rspOf m) 2888
  own : ∀ i < 2888, ¬ σ.own (frameAt m i)
  got : GotApart (rspOf m) 2888
  rc : RcAt m.dmem
  rcNoWrap : NoWrap rcAddr rcSize
  rcOwn : ∀ i < rcSize, ¬ σ.own (rcAddr + BitVec.ofNat 64 i)
  rcApart : Apart rcAddr rcSize (rspOf m - BitVec.ofNat 64 S) (S + 2888)

/-- **The entry state of the announcement**: the `ProverState` at `960(%rsp)` holds `sponge`, with nothing waiting and
no grind's challenge, its proof and openings empty. -/
structure AnnouncePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (m : MachineData) :
    Prop where
  df : m.df = false
  base : ProveFrame rt S σ m
  ps : ProverStateAt σ m.dmem (frameAt m 960) sponge [] [] initHeap
  ground : sponge.ground = none
  pending : sponge.pending = []

/-- The frame's slots the announcement writes, `(offset from RSP, bytes)`: the last table's rows (`192`), `duplex`'s
challenge (`480`), the `ProverState` (`960`), two words set for `commit_keeping` (`848`, `880`); slot `0` is stated with
the stack. -/
def announceSlots : List (Nat × Nat) := [(0, 8), (192, 8), (480, 24), (848, 8), (880, 8), (960, 288)]

/-- The heap of a `ProverState` with no opening, its proof's `Vec` `pv`. -/
def heapOf (pv : VecHdr) : PsHeap := ⟨pv, ⟨0, 8⟩, []⟩

/-- **The state after the announcement**, from `m`, the slots written `slots`: RSP as at the start and RBP `2^61 - 1`
(`commit_keeping` compares a length with it); the runtime at some `σ'` that keeps every live block and its threads and
owns only what it owned or what was not data memory, its only new live block the proof's; at `960(%rsp)` the
`ProverState` whose sponge observed the sizes
and whose proof is their bytes, in the block of `pv`, made of such bytes too, with no opening. -/
structure AnnouncePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (slots : List (Nat × Nat))
    (sponge : Sponge) (xs : List (BitVec 64)) (m m' : MachineData) (σ' : RtState) (pv : VecHdr) : Prop where
  df : m'.df = false
  rsp : rspOf m' = rspOf m
  rbp : reg m' .rbp = BitVec.ofNat 64 (2 ^ 61 - 1)
  inv : rt.Inv σ' m'.dmem
  liveApart : LiveApart σ' m'.dmem
  got : GotSlots σ' m'.dmem
  threads : SameThreads σ σ'
  live : KeepsLive σ σ'
  newLive : ∀ b ∈ σ'.live, b ∈ σ.live ∨ b ∈ pv.block 1
  own : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone
  ps : ProverStateAt σ' m'.dmem (frameAt m 960) (announced sponge xs) (announcedBytes xs) [] (heapOf pv)
  ground : (announced sponge xs).ground = none
  block : ∀ b ∈ pv.block 1, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
    (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone
  kept : KeptOff σ.own m.dmem m'.dmem
  hole : HoleKept m m'
  same : SameOutside m.dmem m'.dmem fun p ↦ σ.own p ∨ (m.dmem.get? p).isNone ∨ scratch m S p ∨
    InRegions (slots.map fun s ↦ (frameAt m s.1, s.2)) p

/-- **The announcement's contract**, from `start` to `stop`: under `duplex`'s contract and `do_reserve_and_handle`'s
on a full `Vec` with `Sr` bytes of stack, or the stop of a failed allocation (`AllocStop`). -/
def AnnounceSpec [Host] (rt : Runtime) (S Sr : Nat) (start stop : Int64) : Prop :=
  duplexStack + 16 ≤ S → Sr + 16 ≤ S → DuplexSpec → ProverAsm.Runtime.X64.ReserveFs.ReserveGrowSpec rt Sr →
    ∀ σ sponge m, AnnouncePre rt S σ sponge m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = stop ∧
      ∃ σ' pv, AnnouncePost rt S σ announceSlots sponge (sizesOf m) m st.data σ' pv) ∨ AllocStop st) ⟨m, start⟩

/-- **The entry state of the two fragments together**, at `.LBB325_466`: `ProverState::new`'s (`InitPre`) with the
frame, the round constants and the runtime (`ProveFrame`). -/
structure StartPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (iv pi : Digest256) (m : MachineData) :
    Prop where
  init : InitPre S iv pi m
  base : ProveFrame rt S σ m

/-- **The state at `commit_keeping`'s start**, from the one at `.LBB325_466`: the `ProverState` seeded with the IV and
the
public input that announced the sizes, and the words `ProverState::new` spilled, which `prove_execution` reads later. -/
structure StartPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (iv pi : Digest256) (m m' : MachineData)
    (σ' : RtState) (pv : VecHdr) : Prop where
  post : AnnouncePost rt S σ (initSlots ++ announceSlots) (seeded iv pi) (sizesOf m) m m' σ' pv
  words : ∀ w ∈ initWords pi m, WordAt m'.dmem (frameAt m w.1) 8 w.2.toNat

end ProverAsm.Contract.Transcript

end
