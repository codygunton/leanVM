module

public import ProverAsm.Bus.X64.Products.CH.Entry
public import ProverAsm.Model.Gkr.Products.Walk

/-!
# `gkr::prove_products_with`: `CH`'s script, child by child

After a quaternary layer's sumcheck at `r` (`afterRounds`), `CH` sends each tree's four children
(`chKid r t i`, the folded layer's tree `t`), tree by tree, samples the low and the high challenge,
and the walk goes on from `n - 2` at the point `[low, high] ++ r.1` with the values `chVals r low
high`, each tree's children interpolated at `low`, then at `high` (`multilinearEval_four`).

- `chKid r t i`: child `i` of tree `t`;
- `chVals r low high`: the values after the layer;
- `chAfterKids a n r j`: what remains after the first `j` children sent (`afterKids_zero`: `afterRounds`;
  `afterKids_succ`: one more child sent; at `12` the two challenges, `afterKids_twelve`).
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Model.Gkr (interp script_sampleN_two_bind multilinearEval_four toList_four)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64

@[expose] public section

/-- Child `i` of tree `t` after the sumcheck at `r`. -/
def chKid (r : List E × GkrFold) (t : Fin 3) (i : Nat) : E := (foldT r.2 t).getD i 0

/-- The values after a quaternary layer at the challenges `low`, `high`: each tree's children
interpolated at `low`, then at `high`. -/
def chVals (r : List E × GkrFold) (low high : E) : List E :=
  (List.finRange 3).map fun t =>
    interp (interp (chKid r t 0) (chKid r t 1) low) (interp (chKid r t 2) (chKid r t 3) low) high

/-- The children `CH` sends, in order: tree by tree, four each. -/
def chKids (r : List E × GkrFold) : List E :=
  (List.finRange 3).flatMap fun t => [chKid r t 0, chKid r t 1, chKid r t 2, chKid r t 3]

/-- **After the two challenges**: the walk from `n - 2` at the point `[low, high] ++ r.1`. -/
def chAfterChl (a : ProductsArgs) (n : Nat) (r : List E × GkrFold) : Script (List E × List E) :=
  .sample fun low => .sample fun high => fromLayer a (n - 2) ⟨chVals r low high, [low, high] ++ r.1⟩

/-- **What remains after the first `j` children sent**. -/
def chAfterKids (a : ProductsArgs) (n : Nat) (r : List E × GkrFold) (j : Nat) : Script (List E × List E) :=
  (Script.sendList ((chKids r).drop j)).bind fun _ => chAfterChl a n r

theorem chKids_length (r : List E × GkrFold) : (chKids r).length = 12 := rfl

/-- **One more child sent**: child `j` of `chKids`, then the rest. -/
theorem afterKids_succ (a : ProductsArgs) (n : Nat) (r : List E × GkrFold) {j : Nat} (hj : j < 12) :
    chAfterKids a n r j = .send ((chKids r).getD j 0) (chAfterKids a n r (j + 1)) := by
  unfold chAfterKids
  rw [List.drop_eq_getElem_cons (by rw [chKids_length]; exact hj), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [chKids_length]; exact hj), Option.getD_some]
  rfl

/-- After the twelve children, the two challenges. -/
theorem afterKids_twelve (a : ProductsArgs) (n : Nat) (r : List E × GkrFold) :
    chAfterKids a n r 12 = chAfterChl a n r := by
  unfold chAfterKids
  rw [List.drop_eq_nil_of_le (by rw [chKids_length])]
  rfl

/-- **`afterRounds` is `chAfterKids` from `0`**, each tree's folded layer of four children. -/
theorem afterKids_zero (a : ProductsArgs) (n : Nat) (r : List E × GkrFold) (h4 : ∀ t, (foldT r.2 t).size = 4) :
    afterRounds a n r = chAfterKids a n r 0 := by
  have e : ∀ t, (foldT r.2 t).toList = [chKid r t 0, chKid r t 1, chKid r t 2, chKid r t 3] :=
    fun t => toList_four (h4 t)
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [foldT] at e0 e1 e2
  unfold afterRounds chAfterKids chAfterChl
  rw [e0, e1, e2, List.drop_zero]
  simp only [chKids, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, Script.sendList, Script.bind, script_sampleN_two_bind,
    multilinearEval_four, chVals, List.map_cons, List.map_nil]
  rfl

end

end ProverAsm.Bus.X64.Products.R
