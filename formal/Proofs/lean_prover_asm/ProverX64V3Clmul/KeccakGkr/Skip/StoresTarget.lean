import ProverX64V3Clmul.KeccakGkr.Skip.CofactorExec
import ProverX64V3Clmul.KeccakGkr.Skip.ExtendExec
import ProverX64V3Clmul.KeccakGkr.Skip.AddMulExec
import ProverAsm.Heavy

/-!
# C9.06: the carry-less stores that feed `SkipBlock`

The statement is on the symbolic values of the stores and has no machine state, so no run can check a premise of it. C9.08 has the machine run that uses these values. `Runtime.Witness.Joint` shows that each environment meets the premises.
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.KeccakGkr

/-- **C9.06: the carry-less stores.** Three facts on what the selected code stores, as symbolic values: each lane of the two cofactors is the model's `cofactor` of the group's values and weights (`CofAtoms`: what the code loads); each
of the extension's stores out of the frame is the model's word; and the stores of the group's sum are the words of `addMul 4 3`. The bounds leave out the cofactors that do not exist and the stores that nothing reads. That a machine
state is the one of the environment, the layout, and the bounds on the degree are C9.08. -/
def CarrylessStores [Kraken.Labels] : Prop :=
  (∀ (env : Env) e w, Skip.CofAtoms env e w → ∀ c < 2, ∀ n < 4, ∀ j : Fin 4,
    (Skip.cofLane c n j).eval env = Skip.cofVal e w c n j) ∧
  (∀ (env : Env) i, i < 92 → (i < 84 ∨ 88 ≤ i) →
    (Skip.extW i).v.eval env = Skip.extModel env (Skip.extW i).r (Skip.extW i).off) ∧
  (∀ (env : Env) gr tr (tot a b : Nat → BitVec 64),
    (∀ k < 4, (Skip.AM.g k).eval env = a k) →
    (∀ k < 3, env.load gr (8 * k) 8 = b k) →
    (∀ t < 7, env.load tr (8 * t) 8 = tot t) →
    ∀ t < 7, ((Skip.amWords gr tr).getD (6 - t) Skip.AM.z).eval env =
      ProverAsm.Model.KeccakGkr.Clmul.addMul 4 3 tot a b t)

theorem CarrylessStores_holds [Kraken.Labels] : CarrylessStores :=
  ⟨fun _ _ _ h _ hc _ hn j ↦ Skip.cofLane_eval h hc hn j, Skip.ext_eval, fun _ _ _ _ _ _ ha hb ht ↦ Skip.amWords_eval ha hb ht⟩

#guard_axioms CarrylessStores_holds

end Deployment.C9.Target
