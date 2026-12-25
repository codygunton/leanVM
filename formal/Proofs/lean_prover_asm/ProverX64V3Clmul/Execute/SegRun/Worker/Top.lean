module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Spec
public import ProverX64V3Clmul.Execute.SegRun.Worker.OutSteps
public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps30
public import ProverX64V3Clmul.Execute.SegRun.Worker.ArgsStep
public import ProverX64V3Clmul.Execute.SegRun.Worker.PostArgs
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainA1
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainA2
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainB
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainG0
public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps25
public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps26
public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps28
public import ProverX64V3Clmul.Execute.SegRun.Worker.LoopA
public import ProverX64V3Clmul.Execute.SegRun.Worker.LoopB

/-!
# The segment worker (x86-64) meets its contract

`body_steps`: every cut of a segment's body, nodes `2` to `46`, steps to a cut of lower measure,
the return or a stop, given the callees' contracts: `malloc`, `calloc`, `free`, `memcpy`,
`Prediction::args`, `Prediction::own`, `walk::<Segment>`, the out's drop, and the g-power table's
blocks read only off the shared reads (`gBlocks_frame`, `SharedLaws`'s).

`worker_spec`: the worker meets `WorkerSpec`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.Execute (GPowTable)
open ProverAsm.Model.Segments (SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpec argsFrame)

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [Host] {k : Nat}

/-- **The callees' contracts** the worker's body calls, for the kit `K`, the runtime `rt` and the
worker's `S` bytes of callees' stack. -/
structure Callees (K : WalkKit T) (rt : Runtime) (S : Nat) : Prop where
  malloc : MallocSpec rt S
  calloc : CallocSpec rt S
  free : FreeSpec rt S
  memcpy : MemcpySpec S
  argsS : argsFrame ≤ S
  args : ArgsSpec rt (S - argsFrame)
  ownS : ownFrame ≤ S
  own : OwnSpec (A := ProverAsm.Model.Segments.Arg) rt (S - ownFrame)
  walk : SegWalkSpec K rt S
  /-- `walk::<Segment>` leaves the hole alone. Internal: its producer is the `HoleKept m m'`
  conjunct SegHandlers12 adds to `SegWalkPost` (pending), whose proof chains the walk's leaves
  (no store maps memory) and its callees' posts. -/
  segWalkHole : ∀ σ plan (x : ProverAsm.Model.Execute.WalkState T × ProverAsm.Model.Segments.SegOut)
    stop pg pgt ga n bl m m', SegWalkPost K rt S σ plan x stop pg pgt ga n bl m m' → HoleKept m m'
  drop : OutDropSpec K rt S
  /-- The g-power table's blocks are read off the shared reads (`SharedLaws.gBlocks_frame`). -/
  gBlocks : ∀ d d' ga g, (∀ p, K.reads p → d'.get? p = d.get? p) →
    K.gBlocks d' ga g = K.gBlocks d ga g

/-- **The body's steps**, from each cut of nodes `2` to `46`. -/
theorem body_steps (hp : Placed code k) {c : Call T} (he : c.Entry)
    (hroom : WorkerRoom c.plan c.s c.p c.bs c.m0) (hc : Callees c.K c.rt c.S) :
    BodySteps k c := by
  intro j hj2 hj46 g st hA
  if h31 : 31 ≤ j then
    exact out_steps he hp hc.memcpy hc.free hc.drop j h31 hj46 g st hA
  else
  obtain ⟨i, rfl⟩ : ∃ i, j = 2 + i := ⟨j - 2, by omega⟩
  match i, h31, hA with
  | 0, _, hA => exact alloc1_step hp he hA
  | 1, _, hA => exact vec1_step hp he hc.malloc hA
  | 2, _, hA => exact one1_step hp he hc.malloc hA
  | 3, _, hA => exact alloc2_step hp he hA
  | 4, _, hA => exact vec2_step hp he hA
  | 5, _, hA => exact one2_step hp he hA
  | 6, _, hA => exact preArgs_step hp he hc.argsS hc.args hA
  | 7, _, hA => exact postArgs_step hp he hc.ownS hc.own hA
  | 8, _, hA => exact group0_step hp he hA
  | 9, _, hA => exact headA_step hp he hA
  | 10, _, hA => exact groupA_step hp he hA
  | 11, _, hA => exact bucketA_step hp he hc.ownS hc.own hA
  | 12, _, hA => exact slotA_step hp he hA
  | 13, _, hA => exact copyA_step hp he hA
  | 14, _, hA => exact eraseA_step hp he hA
  | 15, _, hA => exact delA_step hp he hA
  | 16, _, hA => exact mirA_step hp he hc.ownS hc.own hA
  | 17, _, hA => exact headB_step hp he hA
  | 18, _, hA => exact groupB_step hp he hA
  | 19, _, hA => exact bucketB_step hp he hc.ownS hc.own hA
  | 20, _, hA => exact eraseB_step hp he hA
  | 21, _, hA => exact delB_step hp he hA
  | 22, _, hA => exact mirB_step hp he hc.ownS hc.own hA
  | 23, _, hA => exact postOwn_step hp he hc.malloc hA
  | 24, _, hA => exact mallocS_step hp he hA
  | 25, _, hA => exact copyS_step he hp hA
  | 26, _, hA => exact cntS_step hp he hc.calloc hA
  | 27, _, hA => exact callocC_step hp he hA
  | 28, _, hA => exact atW_step hp he hroom hc.walk hc.segWalkHole hc.gBlocks hA
  | i + 29, h, _ => exact absurd h (by omega)

/-- **The segment worker meets its contract** (`WorkerSpec`), placed anywhere, given its callees'
contracts (`Callees`). -/
theorem worker_spec (hp : Placed code k) {K : WalkKit T} {rt : Runtime} {S : Nat}
    (hc : Callees K rt S) : WorkerSpec K rt S :=
  worker_spec_of hp hc.malloc fun c hK hrt hS he hroom ↦ by
    subst hK hrt hS
    exact body_steps hp he hroom hc

#guard_axioms worker_spec

end

end ProverX64V3Clmul.Execute.SegRun.Worker
