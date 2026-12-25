module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Top
public import ProverX64V3Clmul.Execute.SegRun.Worker.Site
public import ProverX64V3Clmul.Execute.SegRun.Worker.SiteCallees
public import ProverX64V3Clmul.Execute.SegRun.Own.Spec

/-!
# The segment worker's callees from the runtime's contracts

`callees_of_contracts`: `Worker.Callees` at the worker's kit (`workerKit`) from the allocator's
contracts and the placed code of `Prediction::own` and of the output's drop glue. Two callees stay
hypotheses: `Prediction::args` (`ArgsSpec`) and `walk::<Segment>` (`SegWalkSpec`, by
`SegWalk.Loop.walk_seg_spec`). `worker_spec_of_contracts` is `worker_spec` with them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpec argsFrame)

public section

variable [Host] {rt : Runtime} {S0 S off k ko kd ks kr : Nat} {tb cell : BitVec 64}
  {reads : BitVec 64 → Prop}
  {E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}

/-- **The worker's callees** from the runtime's contracts at `S0`, `S0 + 224 ≤ S`, given
`Prediction::args`' and `walk::<Segment>`'s contracts. -/
theorem callees_of_contracts (hpo : Placed ProverX64V3Clmul.Execute.PredictionOwn.code ko)
    (hpd : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hdk : DfKept)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + argsFrame ≤ S)
    (hargs : ArgsSpec rt (S - argsFrame)) (hwalk : SegWalkSpec (SegWalk.Kit.workerKit reads E) rt S) :
    Callees (SegWalk.Kit.workerKit reads E) rt S := by
  have hS' : S0 + 224 ≤ S := hS
  obtain ⟨h1, h2, h3, h4⟩ := Site.alloc_fields hc (S := S) (by omega)
  obtain ⟨o1, -, o3, -⟩ := Site.alloc_fields hc (S := S - ownFrame) (by unfold ownFrame; omega)
  exact
    { malloc := h1
      calloc := h2
      free := h3
      memcpy := h4
      argsS := Nat.le_trans (Nat.le_add_left _ _) hS
      args := hargs
      ownS := by unfold ownFrame; omega
      own := Own.own_spec hpo o1 o3
      walk := hwalk
      drop := SiteCallees.outDrop_of_contracts hpd hps hpr hdk hc (by omega) reads E
      gBlocks := SegWalk.Kit.workerKit_gBlocks reads E }

/-- **The segment worker meets its contract** from the runtime's contracts, given
`Prediction::args`' and `walk::<Segment>`'s. -/
theorem worker_spec_of_contracts (hp : Placed ProverX64V3Clmul.Execute.ExecuteRunClosure0.code k)
    (hpo : Placed ProverX64V3Clmul.Execute.PredictionOwn.code ko)
    (hpd : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hdk : DfKept)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + argsFrame ≤ S)
    (hargs : ArgsSpec rt (S - argsFrame)) (hwalk : SegWalkSpec (SegWalk.Kit.workerKit reads E) rt S) :
    WorkerSpec (SegWalk.Kit.workerKit reads E) rt S :=
  worker_spec hp (callees_of_contracts hpo hpd hps hpr hdk hc hS hargs hwalk)

end

#guard_axioms worker_spec_of_contracts

end ProverX64V3Clmul.Execute.SegRun.Worker
