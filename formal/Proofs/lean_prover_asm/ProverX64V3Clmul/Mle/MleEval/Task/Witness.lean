module

public import ProverX64V3Clmul.Mle.MleEval.Task.Spec
public import ProverX64V3Clmul.Mle.MleEval.Witness
import ProverAsm.Heavy

/-!
# `mle_eval`'s precondition on any thread holds of a state

`task_applies`: on the commitment's witness memory, with the table of `8 = 2^3` words at the point of three
zero scalars (`Witness.mleEval_pre3`), `MleEvalTaskPre` holds with the stack that `mleEvalTask_spec` asks for
`Sc = 160`, on the path through `packed_eq`.
-/

namespace ProverX64V3Clmul.Mle.MleEval.Witness

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Witness.Commit
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalTaskPre)

public section

/-- **`mle_eval`'s contract on any thread applies.** -/
theorem task_applies : Task.taskStack 160 ≤ SW ∧ 3 ≤ (reg sW .r8).toNat ∧
    MleEvalTaskPre rt SW σ tbl [0, 0, 0] sW :=
  ⟨by decide +kernel, by decide +kernel, mleEval_pre3.task (by rw [tbl_length]; rfl)⟩

end

#guard_axioms ProverX64V3Clmul.Mle.MleEval.Witness.task_applies

end ProverX64V3Clmul.Mle.MleEval.Witness
