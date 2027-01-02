module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Merge
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SumModel
public import ProverX64V3Clmul.KeccakGkr.Skip.PoolModel
import ProverAsm.Heavy

/-!
# The workers' totals add up to `mixedTotals`

The reduction of `skip_sums` takes the XOR of the full slots' totals (`mTotal`). A task adds to a total a number that depends on the task only (`gain`), so the XOR over the slots is the total of all tasks in order, whatever claims the workers ran (`mTotal_mixed`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64
open ProverAsm.Runtime hiding Placed
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.Skip
open scoped Polynomial

@[expose] public section

/-- What task `t` adds to total `i`, as a polynomial. -/
noncomputable def gain (M : SkipModel) (i t : ℕ) : (ZMod 2)[X] := wordsPoly 7 ((skipTask M.W M.step M.blocks M.gs M.fresh t).2 i)

end

public section

variable {M : SkipModel}

theorem task_gain (hws : 1600 ≤ M.ws.size) {st : SkipBlock × (ℕ → ℕ → BitVec 64)} (h : st.1.weights = (SkipBlock.new M.ws).weights) {i : ℕ} (hi : i < 65) (t : ℕ) :
    wordsPoly 7 ((skipTask M.W M.step M.blocks M.gs st t).2 i) = wordsPoly 7 (st.2 i) + gain M i t := by
  have a2 := (skipTask_eq M.W M.step M.blocks M.gs st t).2 i hi
  have b2 := (skipTask_eq M.W M.step M.blocks M.gs M.fresh t).2 i hi
  have e : ∀ hh < 2, ∀ bl, getW (st.1.run embedR bl) (slot hh i) = getW (M.fresh.1.run embedR bl) (slot hh i) := fun hh hh2 bl ↦ by
    unfold getW
    rw [get_run embedR bl M.ws hws st.1 h (slot_lt hh2 hi), get_run embedR bl M.ws hws M.fresh.1 rfl (slot_lt hh2 hi)]
  unfold gain
  rw [a2, b2, e 0 (by decide), e 1 (by decide), wordsPoly_addMul (by decide), wordsPoly_addMul (by decide), wordsPoly_addMul (by decide), wordsPoly_addMul (by decide),
    show M.fresh.2 i = fun _ ↦ 0#64 from rfl, wordsPoly_zero, zero_add, add_assoc]

theorem tasks_gain (hws : 1600 ≤ M.ws.size) {i : ℕ} (hi : i < 65) : ∀ (l : List ℕ) {st : SkipBlock × (ℕ → ℕ → BitVec 64)}, st.1.weights = (SkipBlock.new M.ws).weights →
    wordsPoly 7 ((l.foldl (skipTask M.W M.step M.blocks M.gs) st).2 i) = wordsPoly 7 (st.2 i) + (l.map (gain M i)).sum
  | [], st, _ => by simp
  | t :: l, st, h => by
    have h' : (skipTask M.W M.step M.blocks M.gs st t).1.weights = (SkipBlock.new M.ws).weights := (foldl_skipTask_weights M.W M.step M.blocks M.gs [t] st).trans h
    rw [List.foldl_cons, tasks_gain hws hi l h', task_gain hws h hi, List.map_cons, List.sum_cons, add_assoc]

theorem after_tasks (M : SkipModel) (ks : List Claim) : M.after ks = (tasksOf ks).foldl (skipTask M.W M.step M.blocks M.gs) M.fresh := by
  unfold SkipModel.after tasksOf
  rw [List.foldl_flatMap]
  rfl

/-- A slot's total after the claims `ks`. -/
theorem after_gain (hws : 1600 ≤ M.ws.size) {i : ℕ} (hi : i < 65) (ks : List Claim) : wordsPoly 7 ((M.after ks).2 i) = ((tasksOf ks).map (gain M i)).sum := by
  rw [after_tasks, tasks_gain hws hi _ rfl, show M.fresh.2 i = fun _ ↦ 0#64 from rfl, wordsPoly_zero, zero_add]

/-- A sum over the workers' tasks is the sum over all. -/
theorem sum_workersM {A : Type*} [AddCommMonoid A] (f : Nat → A) {T : Nat} : ∀ cs : List Claim, (∀ c ∈ cs, c.worker < T) →
    ∑ w ∈ Finset.range T, ((tasksOf (cs.filter (·.worker == w))).map f).sum = ((tasksOf cs).map f).sum
  | [], _ => by simp [tasksOf]
  | c :: cs, h => by
    have ih := sum_workersM f cs fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have hw : ∀ w, ((tasksOf ((c :: cs).filter (·.worker == w))).map f).sum = (if c.worker = w then ((List.range' c.start (c.stop - c.start)).map f).sum else 0) + ((tasksOf (cs.filter (·.worker == w))).map f).sum := fun w ↦ by
      by_cases e : c.worker = w
      · rw [List.filter_cons_of_pos (by simpa using e), ite_eq_left e]; simp [tasksOf]
      · rw [List.filter_cons_of_neg (by simpa using e), ite_eq_right e, zero_add]
    rw [Finset.sum_congr rfl fun w _ ↦ hw w, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (h c List.mem_cons_self))]
    simp [tasksOf]

theorem mTotal_sum {pl : ℕ → Option Place} {tv : ℕ → ℕ → ℕ → BitVec 64} {i : ℕ} : ∀ (f a : ℕ) (v : ℕ → ℕ → BitVec 64),
    wordsPoly 7 (mTotal pl tv a f v i) = wordsPoly 7 (v i) + ∑ w ∈ Finset.range f, if (pl (a + w)).isSome then wordsPoly 7 (tv (a + w) i) else 0
  | 0, a, v => by simp [mTotal]
  | f + 1, a, v => by
    show wordsPoly 7 (mTotal pl tv (a + 1) f _ i) = _
    rw [mTotal_sum f (a + 1), Finset.sum_range_succ', add_comm (∑ _ ∈ _, _) (ite _ _ _), ← add_assoc]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun w _ ↦ by rw [show a + 1 + w = a + (w + 1) by omega])
    rw [Nat.add_zero]
    by_cases h : (pl a).isSome
    · rw [ite_eq_left h, ite_eq_left h]; exact wordsPoly_xorL 7 (v i) (tv a i)
    · rw [ite_eq_right h, ite_eq_right h, add_zero]

/-- **The XOR of the full slots' totals is the total of all tasks**: worker `w`'s slot is empty where it ran no claim, and else holds the totals after its own. -/
theorem mTotal_mixed (hws : 1600 ≤ M.ws.size) {T : ℕ} {cs : List Claim} (h : Tiles T 0 M.tasks cs) {pl : ℕ → Option Place} {tv : ℕ → ℕ → ℕ → BitVec 64}
    (hp : ∀ w < T, ((pl w).isSome = true ∧ tv w = (M.after (cs.filter (·.worker == w))).2) ∨ ((pl w).isSome = false ∧ cs.filter (·.worker == w) = [])) :
    ∀ i < 65, ∀ t < 7, mTotal pl tv 0 T (fun _ _ ↦ 0#64) i t = mixedTotals M.W M.step M.blocks M.ws M.gs i t := fun i hi ↦ by
  refine wordsPoly_inj ?_
  have hm : wordsPoly 7 (mixedTotals M.W M.step M.blocks M.ws M.gs i) = ((List.range M.tasks).map (gain M i)).sum := by
    have := tasks_gain hws hi (List.range M.tasks) (st := M.fresh) rfl
    rw [show M.fresh.2 i = fun _ ↦ 0#64 from rfl, wordsPoly_zero, zero_add] at this
    exact this
  rw [hm, mTotal_sum, wordsPoly_zero, zero_add]
  have e : ∀ w ∈ Finset.range T, (if (pl (0 + w)).isSome then wordsPoly 7 (tv (0 + w) i) else 0) = ((tasksOf (cs.filter (·.worker == w))).map (gain M i)).sum := fun w hw ↦ by
    rw [Nat.zero_add]
    rcases hp w (Finset.mem_range.mp hw) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, h2, after_gain hws hi]
    · rw [ite_eq_right (by rw [h1]; decide), h2]; rfl
  rw [Finset.sum_congr rfl e, sum_workersM _ _ fun c hc ↦ h.worker_lt c hc, tiles_tasks h, Nat.sub_zero, ← List.range_eq_range']

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.mTotal_mixed
