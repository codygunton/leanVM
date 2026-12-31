module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit

/-!
# C9.06 draft

`ProverFv.Draft.C9.CarrylessStores` (draft `C9Kernels.lean`, text only). The symbolic value of the emitted carry-less stores of `keccak_gkr`: a statement on the model alone (an environment of symbolic registers), no stop and no premise on a state of a run.

The variables, and how each is read from the record:

- `env : Env`: a variable of the model's statement: no value on a record
- `e : ℕ → Ymm`: a variable of the model's statement: no value on a record
- `w : ℕ → ℕ → Ymm`: a variable of the model's statement: no value on a record
- `c : ℕ`: a variable of the model's statement: no value on a record
- `n : ℕ`: a variable of the model's statement: no value on a record
- `j : Fin 4`: a variable of the model's statement: no value on a record
- `env : Env`: a variable of the model's statement: no value on a record
- `i : ℕ`: a variable of the model's statement: no value on a record
- `env : Env`: a variable of the model's statement: no value on a record
- `gr : ℕ`: a variable of the model's statement: no value on a record
- `tr : ℕ`: a variable of the model's statement: no value on a record
- `tot : ℕ → BitVec 64`: a variable of the model's statement: no value on a record
- `a : ℕ → BitVec 64`: a variable of the model's statement: no value on a record
- `b : ℕ → BitVec 64`: a variable of the model's statement: no value on a record
- `t : ℕ`: a variable of the model's statement: no value on a record

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- c1:eval env (cofLane c n ↑j) = cofVal e w c n j
- c2:eval env (extW i).v = extModel env (extW i).r (extW i).off
- c3:eval env ((amWords gr tr).getD (6 - t) z) = addMul 4 3 tot a b t
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowD9_06 : Row where
  id := "C9.06d"
  thm := "ProverFv.Draft.C9.CarrylessStores"
  work := ["C9.06d"]
  stops := []
  premises := [
      -- `c1:CofAtoms` [plain]: CofAtoms env e w
        -- `c1:CofAtoms.ld` [plain]: ∀ x < 4, x ≠ 2 → ∀ (j : Fin 4), env.load 0 (512 * x + 8 * ↑j) 8 = e x j
        -- `c1:CofAtoms.wld` [plain]: ∀ x < 4, ∀ k < 3, (x, k) ≠ (0, 0) → (x, k) ≠ (0, 2) → ∀ (j : Fin 4), env.load 1 (wOff x k + 8 * ↑j) 8 = w x k j
        -- `c1:CofAtoms.r12` [plain]: ∀ (j : Fin 4), lane64 (env.zmms mm12) ↑j = w 0 0 j
        -- `c1:CofAtoms.r14` [plain]: ∀ (j : Fin 4), lane64 (env.zmms mm14) ↑j = w 0 2 j
      .notChecked "c1:CofAtoms.ld" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      .notChecked "c1:CofAtoms.wld" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      .notChecked "c1:CofAtoms.r12" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      .notChecked "c1:CofAtoms.r14" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      -- `c1:lt` [plain]: c < 2
      .notChecked "c1:lt" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      -- `c1:lt#2` [plain]: n < 4
      .notChecked "c1:lt#2" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      -- `c2:lt` [plain]: i < 92
      .notChecked "c2:lt" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      -- `c2:Or` [plain]: i < 84 ∨ 88 ≤ i
      .notChecked "c2:Or" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      -- `c3:forall` [plain]: ∀ k < 4, eval env (g k) = a k
      .notChecked "c3:forall" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      -- `c3:forall#2` [plain]: ∀ k < 3, env.load gr (8 * k) 8 = b k
      .notChecked "c3:forall#2" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      -- `c3:forall#3` [plain]: ∀ t < 7, env.load tr (8 * t) 8 = tot t
      .notChecked "c3:forall#3" "a statement on the model: the symbolic value of the selected stores, no state of a run in it",
      -- `c3:lt` [plain]: t < 7
      .notChecked "c3:lt" "a statement on the model: the symbolic value of the selected stores, no state of a run in it"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
