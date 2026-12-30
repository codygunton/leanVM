module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract

/-!
# `walk::<Segment>` under a run (x86-64): the bytes that the call takes

`WalkIn`: beside `SegWalkPre`, the bytes of the run `E` at the worker's call of the walk. `SegWalkE`: `SegWalkSpec` under `E`, which may stop where `E` may
(`RunCfg.Stp`). The segment's blocks are not in `WalkIn`: they are live (`RunCfg.Ok.live`).
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.Execute (Plan WalkState GPowTable)
open ProverAsm.Model.Segments (SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegWalk (Reads Owns FrozenIsTable)

@[expose] public section

/-- **The bytes that `walk::<Segment>` takes** at the call's state `m`: its stack; to write, the result, the segment, the run, the steps' `Vec` and the
segment's own cells; to read, the cells that the segment reads, the page pointers, the stop, the shared data, the g-power table and its blocks, the program's
sites and the read-only data. -/
structure WalkIn [Kraken.Labels] {T : Type} (E : RunCfg) (K : WalkKit T) (rt : Runtime) (S : Nat) (x : WalkState T × SegOut) (pg : Nat → BitVec 64)
    (pgt ga : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  rt : rt = E.rt
  stk : E.OnStk S m
  res : Owns E (InRange (reg m .rdi) walkResBytes)
  seg : Owns E (InRange (reg m .rdx) segBytes)
  run : Owns E (InRange (reg m .rcx) runBytes)
  lanes : Owns E (InRange (reg m .r8) 24)
  own : Owns E (OwnCells x.2.2.1 pg n)
  cells : ∀ k < pageCells * n, segReads x.2.2.1 k = true → Reads E (InRange (cellAddr pg k) cellBytes)
  pgt : Reads E (InRange pgt (8 * n))
  stop : Reads E (InRange (reg m .r9) 24)
  shared : Reads E K.reads
  /-- The names of the run's streams are short, if the run needs it. -/
  names : SegWalk.AnyStop E ∨ ∀ hs es hc pcs, RunAt m.dmem (reg m .rcx) hs es hc pcs x.2.1 →
    ∀ i < x.2.1.streams.size, SegWalk.NameFew m.dmem (hs.ptr + BitVec.ofNat 64 (40 * i))
  gtab : Reads E (InRange ga Hints.gpowBytes)
  gblocks : Reads E (InRegions (K.gBlocks m.dmem ga x.1.1.g))
  consts : Reads E (InRegions walkConsts)
  segConsts : Reads E (InRegions (HashTable.poolRegions SegWalk.segConsts))
  jt : Reads E (InRegions segJtRegions)
  prog : Reads E (InRange (reg m .rsi + 72#64) 8)
  /-- The program's sites, which `ExecError::new` reads. -/
  sites : ∀ prog, WordAt m.dmem (reg m .rsi + 72#64) 8 prog → Reads E (SegWalk.sitesFoot m.dmem (BitVec.ofNat 64 prog))
  /-- The names in the sites are short, if the run needs it. -/
  short : ∀ prog, WordAt m.dmem (reg m .rsi + 72#64) 8 prog → SegWalk.Short E (SegWalk.sitesFoot m.dmem (BitVec.ofNat 64 prog))
  /-- Frozen bytes are the g-power table's blocks, or `bounded_dlog`'s table once it is published. -/
  frozen : FrozenIsTable E (InRegions (K.gBlocks m.dmem ga x.1.1.g))

/-- **What the walk takes of the model's start** beside `SegWalkPre`, so that no lookup of it panics and its cache's insert has its contract: the segment's cache is
empty, as `segInit` builds it; the run has the plan's streams at least, and the stop's stream is one of them. -/
structure WalkModel {T : Type} (plan : Plan) (stop : ProverAsm.Model.Segments.Stop) (x : WalkState T × SegOut) : Prop where
  cache : x.2.2.1.cache = fun _ ↦ none
  streams : plan.streams.size ≤ x.2.1.streams.size
  stop : ∀ p q n, stop = .at p q n → q < x.2.1.streams.size

/-- **The contract of `walk::<Segment>` under the run `E`.** Each state of the walk has room for its step in the segment's lists, if the run needs it. -/
def SegWalkE [Host] {T : Type} [GPowTable T] [SharedGPowTable T] (E : RunCfg) (K : WalkKit T) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan (x : WalkState T × SegOut) stop pg pgt ga n bl, E.SpecStop (Kraken.label! SegmentsSegment.entryLabel)
    (fun m ↦ SegWalkPre K rt S σ plan x stop pg pgt ga n bl m ∧ WalkIn E K rt S x pg pgt ga n m ∧ WalkModel plan stop x ∧
      (SegWalk.AnyStop E ∨ ProverAsm.Model.Segments.WalkRoom plan x))
    (SegWalkPost K rt S σ plan x stop pg pgt ga n bl)

end

end ProverX64V3Clmul.Execute.SegRun
