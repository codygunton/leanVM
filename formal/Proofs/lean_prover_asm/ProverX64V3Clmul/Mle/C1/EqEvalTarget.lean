import ProverX64V3Clmul.Mle.EqEval.Proof
import ProverAsm.Heavy

/-!
# C1.04, one point: the statement of `eq_eval_spec`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C1.Target

section

open ProverX64V3Clmul ProverX64V3Clmul.Mle ProverX64V3Clmul.Mle.EqEval
open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Field.MultilinearEqEval
  ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll wordAt16)
open ProverX64V3Clmul.Calib (frameEnv frame_rsp frame_noWrap load_ret)
open ProverAsm.Runtime (WordAt addrOf wordOf)
open ProverAsm.FieldE (F192 pair)

/-- **C1.04, one point: `eq_eval`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Placed scalar eq_eval implements the model on the supplied slices and returns ONE on the empty path; assumes the mapped and disjoint
buffers, read-only constants and stack. Not a table fill or BitFold constructor."

The statement covers this: `eqEvalM r x` is the product over the common length of the two slices, and `1` when that length is zero. -/
def eq_eval_spec : Prop :=
  ∀ [Host] {k : Nat}, Placed code k → ∀ (r x : List E),
    Spec (Kraken.label! entryLabel) (EqEvalPre r x) (EqEvalPost r x)

theorem eq_eval_spec_eq : Deployment.C1.Target.eq_eval_spec = type_of% @ProverX64V3Clmul.Mle.EqEval.eq_eval_spec := rfl

theorem eq_eval_spec_holds : Deployment.C1.Target.eq_eval_spec := @ProverX64V3Clmul.Mle.EqEval.eq_eval_spec

end

#guard_axioms eq_eval_spec_eq
#guard_axioms eq_eval_spec_holds

end Deployment.C1.Target
