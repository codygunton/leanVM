module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk

/-!
# `walk::<Segment>` for the segment worker (x86-64)

`walk_worker`: the walk's contract as the worker of `segments::run` takes it (`SegWalkE` for its kit, `Kit.workerKit`), in the run of one claim that may publish the
table. The laws of the heap and of the shared reads hold for this kit (`Kit.heapLaws`, `Kit.sharedLaws_workerKit`), so the premises left are the walk's 22 handlers and
`ExecError::new`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun

public section
variable [Host]

/-- **`walk::<Segment>` as the segment worker calls it** (see the module's docstring). -/
theorem walk_worker {k kD : Nat} {O : OnceCell} {F : List (BitVec 64 × Nat)} {rt0 rt : Runtime} {S0 S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop}
    {m0 : MachineData} {reads : BitVec 64 → Prop} {Ent : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    (hR : (onceCfg O F rt0 S0 tb R W m0).Ok) (hpl : NativeRustcX64.Placed SegmentsSegment.code k) (hpD : NativeRustcX64.Placed TraceRowSetRowSet.code kD)
    (hS : walkFrame + 8 + 40 ≤ S) (hb : (onceCfg O F rt0 S0 tb R W m0).rt.budget ≤ S - (walkFrame + 8))
    (hE : ExecErrorNewE (onceCfg O F rt0 S0 tb R W m0) rt (S - (walkFrame + 8)))
    (hok : ∀ h, HandlerOk (onceCfg O F rt0 S0 tb R W m0) (Kit.workerKit reads Ent) Kit.loopKit rt S h) :
    SegWalkE (onceCfg O F rt0 S0 tb R W m0) (Kit.workerKit reads Ent) rt S :=
  walk_once hR hpl hpD hS (Kit.heapLaws reads Ent) (Kit.sharedLaws_workerKit reads Ent) hb hE hok

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.walk_worker

end ProverX64V3Clmul.Execute.SegWalk.Loop
