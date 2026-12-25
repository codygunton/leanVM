module

public import ProverAsm.Bus.X64.Products.R.Loop
public import ProverAsm.Bus.X64.Products.R.Step
public import ProverAsm.Model.Gkr.Products.Walk

/-!
# `gkr::prove_products_with`: the binary layer's step

The binary layer runs once, at the layers' loop's first turn when `D` is odd: the walk from `D`
levels above the leaves at the empty point. There `gkrStepA … 1` is the combiner sampled, each
tree's two nodes of level `D - 1` sent (`kid`: the stored level's first node and its second, or the
identity when it stores one, `tails_eq`), the challenge `y` sampled, and the walk goes on from
`D - 1` at the point `[y]` with the values `interp` of each tree's nodes at `y` (`fromLayer_bin`).

- `kid a t i`: node `i` of tree `t`'s level `D - 1`;
- `binVals a y`: the values after the step, at the challenge `y`;
- `afterLambda a`: what remains after the combiner: the six nodes sent, the challenge, the walk on.
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Model.Gkr (interp script_bind_assoc script_ret_bind script_sampleE_bind script_sample_bind
  script_sampleN_one_bind multilinearEval_two toList_two)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64

@[expose] public section

/-- Node `i` of tree `t`'s level `D - 1`, the binary layer's children. -/
def kid (a : ProductsArgs) (t : Fin 3) (i : Nat) : E := ((treeLayers a.D (a.P t)).getD (a.D - 1) #[]).getD i 0

/-- The values after the binary layer at the challenge `y`: each tree's nodes interpolated at `y`. -/
def binVals (a : ProductsArgs) (y : E) : List E :=
  [interp (kid a 0 0) (kid a 0 1) y, interp (kid a 1 0) (kid a 1 1) y, interp (kid a 2 0) (kid a 2 1) y]

/-- **After the binary layer's combiner**: the six nodes sent (tree by tree, left then right), the
challenge `y` sampled, the walk from `D - 1` at the point `[y]`, the values `binVals a y`. -/
def afterLambda (a : ProductsArgs) : Script (List E × List E) :=
  .send (kid a 0 0) <| .send (kid a 0 1) <| .send (kid a 1 0) <| .send (kid a 1 1) <|
    .send (kid a 2 0) <| .send (kid a 2 1) <| .sample fun y => fromLayer a (a.D - 1) ⟨binVals a y, [y]⟩

/-- The walk from an odd `n`: a step of one level on the layers `n - 1`, then the walk from `n - 1`. -/
theorem gkrLayersA_odd (A₀ A₁ A₂ : List (Array E)) {n : Nat} (hn : n % 2 = 1) (s : GkrState) :
    gkrLayersA A₀ A₁ A₂ n s =
      (gkrStepA (A₀.getD (n - 1) #[]) (A₁.getD (n - 1) #[]) (A₂.getD (n - 1) #[]) 1 s).bind
        (gkrLayersA A₀ A₁ A₂ (n - 1)) := by
  match n, hn with
  | 1, _ => rfl
  | m + 2, hn =>
    simp only [gkrLayersA, show m % 2 = 1 by omega, ↓reduceIte]
    rfl

/-- Tree `t`'s level `D - 1`: two nodes. -/
theorem kids_size (a : ProductsArgs) (t : Fin 3) (hP : (a.P t).size = 2 ^ a.D) (hD : 0 < a.D) :
    ((treeLayers a.D (a.P t)).getD (a.D - 1) #[]).size = 2 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_treeLayers]; omega), Option.getD_some,
    size_treeLayers, hP, show 2 ^ a.D = 2 * 2 ^ (a.D - 1) by rw [← Nat.pow_succ']; congr 1; omega,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- **The binary layer's step** from `D` (odd) at the empty point: the combiner sampled, then
`afterLambda`. -/
theorem fromLayer_bin (a : ProductsArgs) (hD : a.D % 2 = 1) (hP : ∀ t, (a.P t).size = 2 ^ a.D) {s : GkrState}
    (hs : s.point = []) : fromLayer a a.D s = .sample fun _ => afterLambda a := by
  have h2 := fun t => toList_two (kids_size a t (hP t) (by omega))
  simp only [fromLayer, afterLambda, gkrLayersA_odd _ _ _ hD, gkrStepA, hs, List.map_nil, sumcheckBy,
    script_bind_assoc, script_ret_bind, script_sampleE_bind, script_sample_bind]
  congr 1
  funext _
  simp only [h2, Script.sendList, Script.bind, script_sampleN_one_bind, multilinearEval_two, List.append_nil,
    binVals, kid]

end

end ProverAsm.Bus.X64.Products.R
