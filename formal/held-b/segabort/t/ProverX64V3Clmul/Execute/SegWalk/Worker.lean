module

public import ProverX64V3Clmul.Execute.SegWalk.HandlerCallees
public import ProverX64V3Clmul.Execute.SegWalk.Kit.PlanLen
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Dlog.Run
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Join
import ProverAsm.Heavy

/-!
# `walk::<Segment>` in the run of one claim (x86-64), from its code

`walk_claim`: the walk of one segment, as the segment worker calls it (`Kit.workerKit`), meets its contract `SegWalkE` in the run of a claim that shares `TABLE`
(`ClaimTable`), with `rt.budget + 6128` bytes of stack: the loop (`Loop.walk_worker`), all its handlers (`HandlerCallees.handlers`) and their callees
(`handlerCallees`, `once_dlog_E`), each from its placed code. No callee's contract is a hypothesis.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop (walkFrame)

public section

/-- **`walk::<Segment>` as the segment worker calls it, in the run of one claim.** -/
theorem walk_claim [Host] {k kD : Nat} {F : List (BitVec 64 × Nat)} {rt : Runtime} {S0 T : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop} {m0 : MachineData}
    {d0 : DataMem} {reads : BitVec 64 → Prop} {Ent : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    (h : ClaimTable F S0 R W Z m0 d0) (hpl : Placed SegmentsSegment.code k) (hpD : Placed TraceRowSetRowSet.code kD) (C : CalleeCode) (P : DlogPlaced)
    (hT : rt.budget + 6128 ≤ T) :
    SegWalkE (onceCfg (tableCellZ Z) F rt S0 tb R W m0) (Kit.workerKit reads Ent) (onceCfg (tableCellZ Z) F rt S0 tb R W m0).rt T :=
  have hw : walkFrame + 8 = 2800 := rfl
  have H := handlerCallees (S := rt.budget + 720) (D := rt.budget + 3168) (T := T - (walkFrame + 8)) h.ok once_full C (fun _ hD ↦ once_dlog_E P h hD) (Nat.le_refl _) (by omega)
    (by omega)
  Loop.walk_worker h.ok hpl hpD (by omega) H.budget H.errNew (H.handlers h.ok once_full (Kit.planLenLaw_workerKit reads Ent))

end

#guard_axioms walk_claim

end ProverX64V3Clmul.Execute.SegWalk
