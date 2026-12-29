module

public import ProverX64V3Clmul.Execute.WalkMem.KitDef
public import Bridge.ProverAsm.Statement.Tables
public import ProverAsm.Model.Segments.Glue
public import ProverAsm.Runtime.Hole

/-!
# A call of `segments::run` (x86-64): its context

`Ctx`: what a call quantifies, with the machine at its entry and the code's place; `DispatchEnv`: its environment.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- The stack `segments::run` needs below the caller's `S`: its own frame (six pushes and `2392`
bytes, the return address) and `walk::<Mem>`'s. -/
abbrev segRunFrame : Nat := 2448 + walkFrame

/-- **The pool's environment for a dispatch** (instantiated by `cpu::prove`'s `ProveEnv`): `Ok σ m T`,
the pool is ready for a dispatch on `T` threads in `m` (`TopologyAt T`, `PoolPre`, `PoolLive`), the
calling thread is not a pool task (`IN_TASK` `0`) and no thread panics; `writes m` the bytes a
dispatch writes (the pool's memory, its statics); `reads m` the bytes `Ok` reads, `needs m b` a live
block `Ok` needs kept (one holding bytes it reads, a worker's scratch line), `fresh_ok b` what `Ok`
asks of a block that becomes live (apart from the read-only data it reads). `keep`: the threads
the same, every live block mapped (`LiveApart`, as the runtime keeps them), the bytes `Ok` reads the
same, the blocks it needs live, new blocks
`fresh_ok`, the runtime owning none of what it reads that it did not own or was unmapped, the hole
left alone, keeps `Ok`; `reads_frame`, `writes_frame`: what `Ok` reads and what a dispatch writes are fixed by
those bytes. -/
structure DispatchEnv [Kraken.Labels] where
  Ok : RtState → MachineData → Nat → Prop
  writes : MachineData → BitVec 64 → Prop
  reads : MachineData → BitVec 64 → Prop
  needs : MachineData → BitVec 64 × Nat → Prop
  fresh_ok : BitVec 64 × Nat → Prop
  one_le : ∀ σ m T, Ok σ m T → 1 ≤ T
  keep : ∀ σ σ' m m' T, Ok σ m T → SameThreads σ σ' →
    LiveApart σ' m'.dmem →
    (∀ q, reads m q → m'.dmem.get? q = m.dmem.get? q) →
    (∀ b ∈ σ.live, needs m b → b ∈ σ'.live) →
    (∀ b ∈ σ'.live, b ∉ σ.live → fresh_ok b) →
    (∀ q, reads m q → σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) →
    HoleKept m m' → Ok σ' m' T
  reads_frame : ∀ m m', (∀ q, reads m q → m'.dmem.get? q = m.dmem.get? q) →
    ∀ q, reads m' q ↔ reads m q
  /-- What a dispatch writes is fixed by the bytes `Ok` reads. -/
  writes_frame : ∀ m m', (∀ q, reads m q → m'.dmem.get? q = m.dmem.get? q) →
    ∀ q, writes m' q → writes m q
  /-- A block the allocator hands out (each byte the runtime's or not data memory), not empty and
  not wrapping, is `fresh_ok`. -/
  fresh_ok_of : ∀ σ m T b, Ok σ m T → 0 < b.2 → NoWrap b.1 b.2 →
    (∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) →
    fresh_ok b
  /-- What `Ok` needs is fixed by the bytes it reads. -/
  needs_frame : ∀ m m' b, (∀ q, reads m q → m'.dmem.get? q = m.dmem.get? q) → needs m' b → needs m b
  /-- A block whose bytes the runtime owns or are not data memory, not empty, is not needed (the
  live blocks apart, `LiveApart`, as the runtime keeps them). -/
  not_needs : ∀ σ m T b, Ok σ m T → LiveApart σ m.dmem → 0 < b.2 →
    (∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) →
    ¬ needs m b
  /-- What `Ok` reads is data memory and never the runtime's. -/
  reads_own : ∀ σ m T q, Ok σ m T → reads m q → ¬ σ.own q ∧ (m.dmem.get? q).isSome
  /-- `parallel::num_threads()`, which `segments::run` reads inline: `TOPOLOGY` holds `T`, its
  bytes among what `Ok` reads. -/
  topo : ∀ σ m T, Ok σ m T → TopologyAt T m.dmem
  topoReads : ∀ σ m T, Ok σ m T → ∀ i < topoBytes, reads m (addrOf topologyLabel + BitVec.ofNat 64 i)

end

end ProverX64V3Clmul.Execute.ExecOnce

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- **A call of `segments::run`**: what `SegmentsRunSpec` quantifies, the machine `m0` at the
entry and the code's place `k`. -/
structure Ctx [Kraken.Labels] where
  K : MemWalkKit
  /-- The segment workers' kit's shared reads (`Ctx.KS`). -/
  KSreads : BitVec 64 → Prop
  /-- The segment workers' kit's streams' entries' predicate (`Ctx.KS`). -/
  KSentries : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop
  E : DispatchEnv
  rt : Runtime
  S : Nat
  σ0 : RtState
  plan : Plan
  prog : LeanIsaProgram
  threads : Nat
  x0 : WalkState GPow
  es0 : List ProverAsm.Model.Trace.Emit
  bl0 : List Region
  tb0 : Option GPowHdr
  m0 : MachineData
  k : Nat

namespace Ctx

variable [Kraken.Labels] (c : Ctx)

/-- RSP in the body: the entry's less the six pushes and the 2392 bytes of locals. -/
def R : BitVec 64 := rspOf c.m0 - 2440#64

/-- The entry's machine with the memory `d`: the machine the precondition's facts are about, at a
cut. -/
def virt (d : DataMem) : MachineData := { c.m0 with dmem := d }

end Ctx

end

end ProverX64V3Clmul.Execute.SegRun.Top
