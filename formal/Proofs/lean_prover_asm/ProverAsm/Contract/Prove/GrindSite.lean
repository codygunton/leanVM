module

public import ProverAsm.Contract.Prove.AddScalarSite
public import Bridge.ProverAsm.Statement.TranscriptTier.Grind

/-!
# A call of `ProverState::grind` after a step of the transcript

`ProverState::grind` dispatches, so its precondition (`GrindPre`) speaks of the pool, the workers' scratches and
thread-local storage and the image, besides the `ProverState`. A step of the transcript before the call (`TrStep`: an
`observe`, a `send`, an `add_scalar`) changes none of that. So the enclosing function owes these facts at the step's
start: `GrindReady`.
-/

@[expose] public section

namespace ProverAsm.Contract.GrindSite

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Keccak (firstNonceTables)
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

section
variable [Kraken.Labels]

/-- **What `grind` reads, or the pool's threads use, besides the `ProverState`**: the pool, the statics, `IN_TASK` and
the threads' memory; the vtable and the `tls_index`; the words that only the threads' code reads; `first_nonce`'s
tables; the workers' scratches. -/
def GrindHeld (p wp : BitVec 64) (T : Nat) (tb cell : BitVec 64) (sc : Scratches) (σ : RtState) (d : DataMem)
    (q : BitVec 64) : Prop :=
  (GrindShared p wp T tb cell d q ∨ WorkerMem σ wp T sc.tbs d q) ∨ GrindRo q ∨ (2 ≤ T ∧ ThreadRo q) ∨
    InRegions (tableRegions firstNonceTables) q ∨ InRegions (sc.regions T) q

/-- **What the enclosing function owes at `m` for a later call of `grind`**, its frame `n` bytes from RSP:

- `pre`: a call of `grind` from here would meet `GrindPre`, with the `ProverState` as it is now. Its clauses on the
pool, the scratches, `IN_TASK` and the image are the ones that a transcript step does not give;
- `frame`: the frame holds nothing that `grind` or the pool's threads use (`GrindHeld`). -/
structure GrindReady (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (σ : RtState) (T : Nat) (p wp : BitVec 64)
    (sc : Scratches) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap)
    (ps : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  pre : ∃ mc : MachineData, mc.dmem = m.dmem ∧ rspOf mc = rspOf m - 8#64 ∧ reg mc .rdi = ps ∧
    GrindPre rt S tb cell σ T p wp sc sponge proof openings h mc
  frame : ∀ q, InRange (rspOf m) n q → ¬ GrindHeld p wp T tb cell sc σ m.dmem q

/-- **A step of the transcript**, from the runtime at `σ` in `d` to `σ'` in `d'`, for the `ProverState` at `ps` with the
heap `h`: the proof's block becomes `pv`'s; memory changes in the runtime's memory, what was unmapped, `W`, the
`ProverState` and the proof's old block. -/
structure TrStep (rt : Runtime) (W : BitVec 64 → Prop) (ps : BitVec 64) (h : PsHeap) (σ : RtState) (d : DataMem)
    (σ' : RtState) (pv : VecHdr) (d' : DataMem) : Prop where
  inv : rt.Inv σ' d'
  liveApart : LiveApart σ' d'
  got : GotSlots σ' d'
  threads : SameThreads σ σ'
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions (h.proof.block 1) q
  live : LiveSwap σ σ' (h.proof.block 1) (pv.block 1)
  block : pv.block 1 = h.proof.block 1 ∨ ∀ b ∈ pv.block 1, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
    (d.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions (h.proof.block 1) (b.1 + BitVec.ofNat 64 i)
  kept : KeptOff (fun q ↦ σ.own q ∨ InRegions (h.proof.block 1) q) d d'
  same : SameOutside d d' fun q ↦ σ.own q ∨ (d.get? q).isNone ∨ W q ∨ InRange ps psSize q ∨
    InRegions (h.proof.block 1) q

end

end ProverAsm.Contract.GrindSite

end
