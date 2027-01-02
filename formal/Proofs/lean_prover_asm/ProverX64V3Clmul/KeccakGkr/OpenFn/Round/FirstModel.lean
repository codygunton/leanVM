module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.RowsInv
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.RowsModel
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Link
public import ProverAsm.Model.KeccakGkr.Open.Open

/-!
# The rows that the rounds over the step start with

- `firstIn`: the row closure's inputs: the claim's weights `mu`, the packs' equality table, `eq`, the inputs' step sums and the instance's;
- `first_row`, `first_sums`: the rows that it makes are those of `stepStart`, and the sums over them the first message;
- `first_elem`: its elements.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open ProverAsm.Model.KeccakGkr
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState InstanceAt)
open ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.Prove (drive)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

/-- **The inputs of the closure that makes the first rows.** -/
def firstIn (c : OCall) (gamma : E) : OpenIn where
  mu j := lE (c.cl.mu.getD j 0)
  pack j := lE (c.pack.getD j 0)
  eq j := lE (c.mv.eq.getD j 0)
  inputSums j := lE (c.inSums.getD j 0)
  sums j k := lE (c.mv.ai.sums.getD (2 * j + k.val) 0)
  gamma := lE gamma

/-- The state before the first round. -/
def firstStep (c : OCall) (gamma : E) : StepState := ⟨gamma, [], c.input.stepStart gamma⟩

end

public section

variable {c : OCall} {gamma : E} {A : OpenAddrs}

theorem shape_eq : c.shape = shapeOf c.P := rfl

/-- The inputs' step sums are the specification's. -/
theorem inSums_at (hP : 5 ≤ c.P) {x : Nat} (hx : x < c.n) : c.inSums.getD x 0 = (LeanVM.Prover.KeccakGkr.stepSums c.input.col (c.P + 4) c.input.inputW).getD x 0 := by
  have hinputs : c.inputsT.size = 4096 := by
    show (slotWeights (shapeOf c.P) c.cl 0 (shapeOf c.P).segments).size = _
    rw [size_slotWeights, slotLog_shapeOf]; rfl
  have hW : ∀ o < 64, ∀ z < 64, c.inputsT.getD (64 * o + z) 0 = c.input.inputW o z := by
    intro o ho z hz
    show (slotWeights (shapeOf c.P) c.cl 0 (shapeOf c.P).segments).getD (64 * o + z) 0 = _
    rw [slotWeights_getD _ _ _ _ (by rw [slotLog_shapeOf]; exact ho) hz, packVars_shapeOf, segments_shapeOf]
    show _ = LeanVM.Prover.KeccakGkr.slotWeightOf _ _ 0 _ o z
    rw [keccakSegments_eq]
    rfl
  have h := stepSums_eq_spec c.P c.col [c.inputsT] hP hx (k := 0) (by simp) (by rw [List.getD_cons_zero]; exact hinputs)
  simp only [List.length_singleton, one_mul, add_zero, List.getD_cons_zero] at h
  exact h.trans (stepSumsSpec_congr _ _ hW hx)

/-- **The first rows are those of the specification's state.** -/
theorem first_row (hP : 5 ≤ c.P) (hi : InstanceAt c.input c.mv.ai) {t : Nat} (ht : t < c.n) : ∃ A0 A1 B0 B1 : Array E, (firstStep c gamma).st = ⟨1, [(A0, B0), (A1, B1)]⟩ ∧ A0.size = c.n ∧ A1 = c.mv.eq ∧
    rowE (openSrc A c.n (firstIn c gamma)).row t = row4 A0 A1 B0 B1 t := by
  refine ⟨_, _, _, _, rfl, Array.size_ofFn .., rfl, ?_⟩
  rw [openSrc_rowE]
  have h1 := (hi.sums t ht).1
  have h2 := (hi.sums t ht).2
  unfold row4
  have g : ∀ f : Fin (2 ^ (c.P + 4)) → E, (Array.ofFn f).getD t 0 = f ⟨t, ht⟩ := fun f ↦ getD_ofFn_lt _ ht 0
  ext k hk
  interval_cases k
  · refine Eq.trans ?_ (g _).symm
    rfl
  · rfl
  · exact inSums_at hP ht
  · refine Eq.trans ?_ (g _).symm
    show gamma * (c.mv.ai.sums.getD (2 * t) 0 + gamma * c.mv.ai.sums.getD (2 * t + 1) 0) = _
    rw [h1, h2]

/-- **The sums over the first rows are the first message's values.** -/
theorem first_sums (hP : 5 ≤ c.P) (hi : InstanceAt c.input c.mv.ai) (he : c.mv.eq.size = c.n) :
    (rowsAndSums c.n (rowE (openSrc A c.n (firstIn c gamma)).row)).2 = (zeroOf (firstStep c gamma).st, infOf (firstStep c gamma).st) := by
  have h0 : 0 < c.n := Nat.two_pow_pos _
  obtain ⟨A0, A1, B0, B1, hx, hA0, hA1, -⟩ := first_row (A := A) (gamma := gamma) hP hi h0
  have hr : ∀ t < c.n, rowE (openSrc A c.n (firstIn c gamma)).row t = row4 A0 A1 B0 B1 t := fun t ht ↦ by
    obtain ⟨A0', A1', B0', B1', hx', -, -, h⟩ := first_row (A := A) (gamma := gamma) hP hi ht
    rw [hx] at hx'
    simp only [LeanVM.Prover.KeccakGkr.OpenState.mk.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hx'
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hx'
    exact h
  rw [rowsAndSums_congr hr, rowsAndSums_sums _ _ _ _ ⟨_, rfl⟩ (by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (c.P + 4) := Nat.pow_le_pow_right (by decide) (by omega)) hA0 (by rw [hA1, he]), hx]
  unfold zeroOf infOf
  simp only [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD, List.head?_eq_getElem?]

/-- Element `k` of the first row `t`. -/
theorem first_elem (hP : 5 ≤ c.P) (hi : InstanceAt c.input c.mv.ai) {t : Nat} (ht : t < c.n) (j : Fin 4) : (openSrc A c.n (firstIn c gamma)).row t j = lE (((firstStep c gamma).rows c.n).getD (4 * t + j.val) 0) := by
  obtain ⟨A0, A1, B0, B1, hx, -, -, h⟩ := first_row (A := A) (gamma := gamma) hP hi ht
  rw [rows_at hx ht j.isLt, ← h]
  simp only [rowE, Vector.getElem_ofFn]
  rfl

end

#guard_axioms first_sums
#guard_axioms first_elem

end ProverX64V3Clmul.KeccakGkr.OpenFn
