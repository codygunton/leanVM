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

/-- **`walk::<Segment>` as the segment worker calls it, in the run of one claim, its stop set `Stp` named**: any set that has each entry of a failed allocation
that a growth of a valid layout makes. -/
theorem walk_claim_at [Host] {k kD : Nat} {F : List (BitVec 64 × Nat)} {rt : Runtime} {S0 T : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop} {m0 : MachineData}
    {d0 : DataMem} {reads : BitVec 64 → Prop} {Ent : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    (h : ClaimTable F S0 R W Z m0 d0) (hpl : Placed SegmentsSegment.code k) (hpD : Placed TraceRowSetRowSet.code kD) (C : CalleeCode) (P : DlogPlaced)
    (hT : rt.budget + 6128 ≤ T) {Stp : MachineState → Prop} (hP : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) :
    SegWalkE ({ onceCfg (tableCellZ Z) F rt S0 tb R W m0 with Stp := Stp } : RunCfg) (Kit.workerKit reads Ent) (onceCfg (tableCellZ Z) F rt S0 tb R W m0).rt T :=
  have hw : walkFrame + 8 = 2800 := rfl
  have hF : ({ onceCfg (tableCellZ Z) F rt S0 tb R W m0 with Stp := Stp } : RunCfg).Full :=
    ⟨(once_full : (onceCfg (tableCellZ Z) F rt S0 tb R W m0).Full).kept⟩
  have hE : ({ onceCfg (tableCellZ Z) F rt S0 tb R W m0 with Stp := Stp } : RunCfg).Ok := h.okAt hP
  have H := handlerCallees (E := { onceCfg (tableCellZ Z) F rt S0 tb R W m0 with Stp := Stp }) (S := rt.budget + 720) (D := rt.budget + 3168) (T := T - (walkFrame + 8))
    hE hF C (fun _ hD ↦ once_dlog_at P h hD hP) (Nat.le_refl _) (by omega) (by omega)
  Loop.walk_specE hE hF hpl hpD (by omega) (Kit.heapLaws reads Ent) (Kit.sharedLaws_workerKit reads Ent) H.budget H.errNew
    (H.handlers hE hF (Kit.planLenLaw_workerKit reads Ent))

end

#guard_axioms walk_claim
#guard_axioms walk_claim_at

end ProverX64V3Clmul.Execute.SegWalk
