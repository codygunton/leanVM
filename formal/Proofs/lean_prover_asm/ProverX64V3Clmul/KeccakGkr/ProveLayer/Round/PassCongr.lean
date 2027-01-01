module

public import ProverAsm.Model.KeccakGkr.Callees.Model
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Contract
import ProverAsm.Model.KeccakGkr.Power.Value

/-!
# A pass's sums depend on its rows' words only

`quadSums_congr`: `Round::add`'s sums are the same for rows with the same `4800` words; `addQuad_congr`: so are `taskSums`' and the model's `addQuadW`; `evalSums_congr`: a sum's value depends on its nine words.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addQuadWords)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

public section

theorem mulSplit_congr (F : PowerField) {a a' : Nat → Nat} (h : ∀ k < 3, a k = a' k) (sp : Nat → Nat → Nat) : F.mulSplit a sp = F.mulSplit a' sp := by
  unfold PowerField.mulSplit PowerField.addSplit
  refine congrArg F.reduce4 (foldl_range_congr 3 (fun acc k hk ↦ ?_) _)
  rw [h k hk]

/-- **The sums of a quad** depend on the rows' words below `4800`. -/
theorem quadSums_congr (F : PowerField) (a c : Nat → Nat) {t t' : Fin 4 → Nat → Nat} (h : ∀ i, ∀ w < 4800, t i w = t' i w) :
    F.quadSumsPortable a c t 1600 64 roundSources = F.quadSumsPortable a c t' 1600 64 roundSources := by
  unfold PowerField.quadSumsPortable
  refine foldl_range_congr _ (fun sums idx hidx ↦ foldl_range_congr _ (fun sums o ho ↦ ?_) sums) _
  have hs : (roundSources idx).1 + 64 ≤ 1600 ∧ (roundSources idx).2 + 64 ≤ 1600 :=
    (by decide +kernel : ∀ idx < 1600 / 64, (roundSources idx).1 + 64 ≤ 1600 ∧ (roundSources idx).2 + 64 ≤ 1600) idx hidx
  have e1 : ∀ i, F.mulSplit (get (t i) 1600 ((roundSources idx).1 + o)) = F.mulSplit (get (t' i) 1600 ((roundSources idx).1 + o)) := fun i ↦ by
    funext sp
    exact mulSplit_congr F (fun k hk ↦ h i _ (by omega)) sp
  have e2 : ∀ i, ∀ k < 3, get (t i) 1600 ((roundSources idx).2 + o) k = get (t' i) 1600 ((roundSources idx).2 + o) k := fun i k hk ↦ h i _ (by omega)
  funext m
  simp only [e1]
  refine addMul_congr (fun _ _ ↦ ?_) (fun k hk ↦ ?_) _
  · fin_cases m <;> rfl
  · fin_cases m <;> simp only [PowerField.quadTerms, add, e2 _ k hk]

/-- **A quad added to the sums**, the contract's form: the model's `addQuadW` for rows with the same words. -/
theorem addQuad_eq (tb : ℕ → ℕ → Limbs) (s : E) (rd : ProverAsm.Model.KeccakGkr.Layer.RoundData) (sums : SumsW) {t t' : Fin 4 → ℕ → ℕ} (h : ∀ i, ∀ w < 4800, t i w = t' i w) (eq : E) :
    addQuadWords (fieldOf tb s) tb ((fieldOf tb s).splitRow (rowWords tb fun j ↦ rd.weights.getD j 0) keccakBits) (rowWords tb rd.constant) t sums (toF eq) = addQuadW tb s rd sums t' eq := by
  have := quadSums_congr (fieldOf tb s) ((fieldOf tb s).splitRow (rowWords tb fun j ↦ rd.weights.getD j 0) keccakBits) (rowWords tb rd.constant) h
  funext m
  show ProverAsm.Model.KeccakGkr.Power.addMul 6 3 _ _ _ = ProverAsm.Model.KeccakGkr.Power.addMul 6 3 _ _ _
  refine congrArg (fun v ↦ ProverAsm.Model.KeccakGkr.Power.addMul 6 3 v _ (sums m)) ?_
  exact congrFun this m

/-- A sum's value depends on its nine words. -/
theorem evalSums_congr (s : E) {w w' : ℕ → ℕ} (h : ∀ k < 9, w k = w' k) : evalSums s w = evalSums s w' := by
  unfold evalSums PolyEval.eval
  refine foldl_range_congr _ (fun acc k hk ↦ ?_) _
  simp only [h (k / 8) (by omega)]

end

#guard_axioms addQuad_eq
#guard_axioms evalSums_congr

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
