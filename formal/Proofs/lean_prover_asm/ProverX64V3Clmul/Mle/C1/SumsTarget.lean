import ProverX64V3Clmul.Mle.MleEval.RowLoop
import ProverAsm.Heavy

/-!
# C1.01, the sums over `F192`: the statements of `dot_step` and `row_end`, written out

`mle_eval` sums products of `F192` weights and `F64` words without reducing them, and reduces the sum once a row. `dot_step` is one
turn of the loop, `row_end` is the reduction. Each `def` has the landed statement with its arguments in the text. It is that statement by
definition (`…_eq`), so the landed theorem proves it (`…_holds`).
-/

namespace Deployment.C1.Target

section

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Mle.MleEval (RowCtx RowPre DotAt AtFold AtL21 AtL24)

/-- **C1.01, the sum stays unreduced.** The text was not fixed in advance: it repeats the landed statement.

One turn of the loop at 92 to 129 of `mle_eval` adds eight products to the sum in three vector registers (`DotAt.acc`, `AtFold.acc`: the sum
`accN` after `c` chunks). No reduction takes place here. The contract C1.01 asks: "distinguish delayed reduction from the final field value". -/
def dot_step : Prop :=
  ∀ [Host] {k : Nat} {X : RowCtx} {m1 : MachineData}, Placed ProverX64V3Clmul.Field.MultilinearMleEval.code k → RowPre X m1 →
    ∀ {h c : Nat} {st : MachineState}, DotAt k X m1 h c st →
      Eventually (step1 Host.exe) (fun st' ↦ DotAt k X m1 h (c + 1) st' ∨ AtFold k X m1 h st') st

/-- **C1.01, the reduced sum.** The text was not fixed in advance: it repeats the landed statement.

From the last turn's sum at 129, the code folds and reduces the sum and stores the row's field value `rowVal` (`AtL21.rows`, `AtL24.rows`).

The two texts cover this loop only. The other places with a sum over `F192` are in the map of the carry-less functions. -/
def row_end : Prop :=
  ∀ [Host] {k : Nat} {X : RowCtx} {m1 : MachineData}, Placed ProverX64V3Clmul.Field.MultilinearMleEval.code k → RowPre X m1 →
    ∀ {h : Nat} {st : MachineState}, AtFold k X m1 h st →
      Eventually (step1 Host.exe) (fun st' ↦ AtL21 k X m1 (h + 1) st' ∨ AtL24 k X m1 st') st

theorem dot_step_eq : Deployment.C1.Target.dot_step = type_of% @ProverX64V3Clmul.Mle.MleEval.dot_step_run := rfl

theorem dot_step_holds : Deployment.C1.Target.dot_step := @ProverX64V3Clmul.Mle.MleEval.dot_step_run

theorem row_end_eq : Deployment.C1.Target.row_end = type_of% @ProverX64V3Clmul.Mle.MleEval.row_end_run := rfl

theorem row_end_holds : Deployment.C1.Target.row_end := @ProverX64V3Clmul.Mle.MleEval.row_end_run

/-- **C1.01, the sums over `F192` in `mle_eval`.** The row of the work plan names one text for the two statements above. -/
def delayedSum : Prop := Deployment.C1.Target.dot_step ∧ Deployment.C1.Target.row_end

theorem delayedSum_holds : Deployment.C1.Target.delayedSum := ⟨Deployment.C1.Target.dot_step_holds, Deployment.C1.Target.row_end_holds⟩

end

#guard_axioms dot_step_eq
#guard_axioms dot_step_holds
#guard_axioms row_end_eq
#guard_axioms row_end_holds
#guard_axioms delayedSum_holds

end Deployment.C1.Target
