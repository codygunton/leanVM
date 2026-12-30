module

public import ProverX64V3Clmul.Execute.SegRun.Own.Spec
public import ProverX64V3Clmul.Hints.ClaimTable
import ProverAsm.Heavy

/-!
# `Prediction::own` in the run of one claim (x86-64), from its code

`own_claim`: `Prediction::own`, as the segment worker calls it with `T` bytes of stack for its callees, meets its contract `OwnE` in the run of a claim that shares
`TABLE` (`ClaimTable`): the frame fits, and `malloc` and `free` have the runtime's budget below it. It calls no other function that returns: its one stop is a failed
allocation. The two parts are `Worker.Callees`' `ownS` and `own`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Hints

public section

/-- **`Prediction::own` as the segment worker calls it, in the run of one claim.** -/
theorem own_claim [Host] {A : Type} {k : Nat} {F : List (BitVec 64 × Nat)} {rt : Runtime} {S0 T : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop}
    {m0 : MachineData} {d0 : DataMem} (h : ClaimTable F S0 R W Z m0 d0) (hpl : Placed ProverX64V3Clmul.Execute.PredictionOwn.code k)
    (hT : rt.budget + ownFrame ≤ T) :
    ownFrame ≤ T ∧ Worker.OwnE (A := A) (onceCfg (tableCellZ Z) F rt S0 tb R W m0) (onceCfg (tableCellZ Z) F rt S0 tb R W m0).rt (T - ownFrame) :=
  ⟨Nat.le_trans (Nat.le_add_left ..) hT, own_specE hpl h.ok (Nat.le_sub_of_add_le hT)⟩

/-- **`own_claim` with the claim's stop set `P` named.** -/
theorem own_claim_at [Host] {A : Type} {k : Nat} {F : List (BitVec 64 × Nat)} {rt : Runtime} {S0 T : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop}
    {m0 : MachineData} {d0 : DataMem} (h : ClaimTable F S0 R W Z m0 d0) (hpl : Placed ProverX64V3Clmul.Execute.PredictionOwn.code k)
    (hT : rt.budget + ownFrame ≤ T) {P : MachineState → Prop} (hP : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → P st) :
    ownFrame ≤ T ∧ Worker.OwnE (A := A) ({ onceCfg (tableCellZ Z) F rt S0 tb R W m0 with Stp := P } : RunCfg) (onceCfg (tableCellZ Z) F rt S0 tb R W m0).rt (T - ownFrame) :=
  ⟨Nat.le_trans (Nat.le_add_left ..) hT, own_specE hpl (h.okAt hP) (Nat.le_sub_of_add_le hT)⟩

end

#guard_axioms own_claim
#guard_axioms own_claim_at

end ProverX64V3Clmul.Execute.SegRun.Own
