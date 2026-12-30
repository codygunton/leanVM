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
# The segment worker's run (x86-64)

`body_steps`: every cut of a segment's body, nodes `2` to `46`, steps to a cut of lower measure, the return or a stop, given the callees' contracts in the run `ρ`:
`Prediction::args`, `Prediction::own`, `walk::<Segment>`, the out's drop, and the g-power table's blocks read only off the shared reads (`gBlocks_frame`,
`SharedLaws`'s).

`worker_run`: the worker's run returns as `WorkerPost` says, or stops at an allocation failure.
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

/-- **The callees' contracts** that the worker's body takes in the run `ρ`, for the kit `K`, the runtime `rt` and the worker's `S` bytes of callees' stack. The C
library's are the run's own (`On`). -/
structure Callees (ρ : RunCfg) (K : WalkKit T) (rt : Runtime) (S : Nat) : Prop where
  argsS : argsFrame ≤ S
  args : ArgsE ρ rt (S - argsFrame)
  ownS : ownFrame ≤ S
  own : OwnE (A := ProverAsm.Model.Segments.Arg) ρ rt (S - ownFrame)
  walk : SegWalkE ρ K rt S
  drop : OutDropE ρ K rt S
  /-- The g-power table's blocks are read off the shared reads (`SharedLaws.gBlocks_frame`). -/
  gBlocks : ∀ d d' ga g, (∀ p, K.reads p → d'.get? p = d.get? p) →
    K.gBlocks d' ga g = K.gBlocks d ga g

/-- **The body's steps**, from each cut of nodes `2` to `46`. -/
theorem body_steps (hp : Placed code k) {c : Call T} (he : c.Entry)
    (hroom : WorkerRoom c.plan c.s c.p c.bs c.m0) {ρ : RunCfg} (hρ : On ρ c)
    (hlists : SegWalk.AnyStop ρ ∨ ∀ cc, ProverAsm.Model.Segments.WalkRoom c.plan (c.x0 cc)) (hc : Callees ρ c.K c.rt c.S) :
    BodySteps k ρ c := by
  intro j hj2 hj46 g st hA
  if h31 : 31 ≤ j then
    exact out_steps he hρ hp hc.drop j h31 hj46 g st hA
  else
  obtain ⟨i, rfl⟩ : ∃ i, j = 2 + i := ⟨j - 2, by omega⟩
  match i, h31, hA with
  | 0, _, hA => exact alloc1_step hp he hρ hA
  | 1, _, hA => exact vec1_step hp he hρ hA
  | 2, _, hA => exact one1_step hp he hρ hA
  | 3, _, hA => exact alloc2_step hp he hρ hA
  | 4, _, hA => exact vec2_step hp he hρ hA
  | 5, _, hA => exact one2_step hp he hρ hA
  | 6, _, hA => exact preArgs_step hp he hρ hc.argsS hc.args hA
  | 7, _, hA => exact postArgs_step hp he hρ hc.ownS hc.own hA
  | 8, _, hA => exact group0_step hp he hρ hA
  | 9, _, hA => exact headA_step hp he hρ hA
  | 10, _, hA => exact groupA_step hp he hρ hA
  | 11, _, hA => exact bucketA_step hp he hρ hc.ownS hc.own hA
  | 12, _, hA => exact slotA_step hp he hρ hA
  | 13, _, hA => exact copyA_step hp he hρ hA
  | 14, _, hA => exact eraseA_step hp he hρ hA
  | 15, _, hA => exact delA_step hp he hρ hA
  | 16, _, hA => exact mirA_step hp he hρ hc.ownS hc.own hA
  | 17, _, hA => exact headB_step hp he hρ hA
  | 18, _, hA => exact groupB_step hp he hρ hA
  | 19, _, hA => exact bucketB_step hp he hρ hc.ownS hc.own hA
  | 20, _, hA => exact eraseB_step hp he hρ hA
  | 21, _, hA => exact delB_step hp he hρ hA
  | 22, _, hA => exact mirB_step hp he hρ hc.ownS hc.own hA
  | 23, _, hA => exact postOwn_step hp he hρ hA
  | 24, _, hA => exact mallocS_step hp he hρ hA
  | 25, _, hA => exact copyS_step he hρ hp hA
  | 26, _, hA => exact cntS_step hp he hρ hA
  | 27, _, hA => exact callocC_step hp he hρ hA
  | 28, _, hA => exact atW_step hp he hρ hroom hlists hc.walk hc.gBlocks hA
  | i + 29, h, _ => exact absurd h (by omega)

/-- **The segment worker's run** `ρ` returns as `WorkerPost` says or stops, placed anywhere, given its callees' contracts (`Callees`). `hlists`: each state of
the segments' walks has room for its step in the segment's lists, if the run needs it. -/
theorem worker_run (hp : Placed code k) {c : Call T} (he : c.Entry) (hroom : WorkerRoom c.plan c.s c.p c.bs c.m0) {ρ : RunCfg} (hρ : On ρ c)
    (hlists : SegWalk.AnyStop ρ ∨ ∀ cc, ProverAsm.Model.Segments.WalkRoom c.plan (c.x0 cc)) (hc : Callees ρ c.K c.rt c.S) : Eventually ρ.tr (Q ρ c) ⟨c.m0, Kraken.label! ExecuteRunClosure0.entryLabel⟩ :=
  worker_run_of hp he hρ (body_steps hp he hroom hρ hlists hc)

#guard_axioms worker_run

end

end ProverX64V3Clmul.Execute.SegRun.Worker
