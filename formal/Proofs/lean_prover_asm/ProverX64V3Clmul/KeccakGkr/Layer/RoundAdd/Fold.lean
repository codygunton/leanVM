module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Lanes

/-!
# `quad_sums`' fold, a run's four positions at a time

`quadSumsPortable` over `Round::add`'s 25 runs of 64 positions (`quadSums_eq`) is `qsRuns 25`: run
`idx` is `qsRun idx 64`, its positions `o` one by one (`qsBody`, the model's body as `laneTerms`).
The machine's inner loop does four positions an iteration (`qsRun_chunk`) and keeps each sum as an
accumulator's polynomial (`accPoly`); here are the facts its invariants need, at `X`:

- `qsRun_four`: four positions add their entries' products, as `accPoly_lanes` says an iteration
  adds them to an accumulator;
- `qsRuns_succ`: a whole run ends where the next starts;
- `wordsPoly_combW`: the six words `b40` combines from an accumulator's slots are its polynomial.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open Polynomial BinaryField ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- Position `o` of run `idx` of `quad_sums`: each sum `m` gains the product of `quadTerms`' pair
`m` there. -/
def qsBody (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (idx : ℕ)
    (sums : Fin 8 → ℕ → ℕ) (o : ℕ) : Fin 8 → ℕ → ℕ :=
  fun m ↦ addMul 3 3
    (laneTerms F a c t (64 * idx) (roundSources idx).1 (roundSources idx).2 o m).1
    (laneTerms F a c t (64 * idx) (roundSources idx).1 (roundSources idx).2 o m).2 (sums m)

/-- The first `n` positions of run `idx`, from `sums`. -/
def qsRun (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (idx n : ℕ)
    (sums : Fin 8 → ℕ → ℕ) : Fin 8 → ℕ → ℕ :=
  (List.range n).foldl (qsBody F a c t idx) sums

/-- The first `n` runs, from zero. -/
def qsRuns (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (n : ℕ) : Fin 8 → ℕ → ℕ :=
  (List.range n).foldl (fun sums idx ↦ qsRun F a c t idx 64 sums) fun _ _ ↦ 0

/-- Six words from an accumulator's five slots: slot `t`'s low words (`0`, `2`) at word `t`, its
high words (`1`, `3`) at word `t + 1`. -/
def combW (acc : ℕ → Ymm) (k : ℕ) : BitVec 64 :=
  (if k < 5 then acc k 0 ^^^ acc k 2 else 0#64) ^^^
    (if 0 < k ∧ k ≤ 5 then acc (k - 1) 1 ^^^ acc (k - 1) 3 else 0#64)

end

public section

variable {F : PowerField} {a c : ℕ → ℕ} {t : Fin 4 → ℕ → ℕ}

/-- **`Round::add`'s `quad_sums` is `qsRuns 25`.** -/
theorem quadSums_eq : F.quadSumsPortable a c t width 64 roundSources = qsRuns F a c t 25 := rfl

/-- The runs from zero are zero. -/
theorem qsRuns_zero : qsRuns F a c t 0 = fun _ _ ↦ 0 := rfl

/-- **A whole run** ends where the next starts. -/
theorem qsRuns_succ (n : ℕ) :
    qsRuns F a c t (n + 1) = qsRun F a c t n 64 (qsRuns F a c t n) := by
  rw [qsRuns, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- No positions keep the sums. -/
theorem qsRun_zero (idx : ℕ) (sums : Fin 8 → ℕ → ℕ) : qsRun F a c t idx 0 sums = sums := rfl

/-- **Four more positions**: the positions `4 j` to `4 j + 3`, after the first `4 j`. -/
theorem qsRun_chunk (idx j : ℕ) (sums : Fin 8 → ℕ → ℕ) :
    qsRun F a c t idx (4 * j + 4) sums =
      (List.range 4).foldl (fun s e ↦ qsBody F a c t idx s (4 * j + e))
        (qsRun F a c t idx (4 * j) sums) := by
  rw [qsRun, List.range_add, List.foldl_append, List.foldl_map]
  rfl

/-- `laneTerms` from a shifted start. -/
theorem laneTerms_shift (p0 q1 q2 d e : ℕ) :
    laneTerms F a c t (p0 + d) (q1 + d) (q2 + d) e = laneTerms F a c t p0 q1 q2 (d + e) := by
  simp only [laneTerms, Nat.add_assoc]

/-- A loop whose steps keep `P` and add `f i` to the polynomial `v` adds their sum. -/
theorem foldl_poly {α : Type} (P : α → Prop) (v : α → (ZMod 2)[X]) (step : α → ℕ → α)
    (f : ℕ → (ZMod 2)[X]) (n : ℕ)
    (hstep : ∀ acc, ∀ i < n, P acc → P (step acc i) ∧ v (step acc i) = v acc + f i)
    (x0 : α) (hx : P x0) :
    P ((List.range n).foldl step x0) ∧
      v ((List.range n).foldl step x0) = v x0 + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    obtain ⟨hP, hv⟩ := ih (fun acc i hi ↦ hstep acc i (by omega))
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hP', hv'⟩ := hstep _ n (by omega) hP
    refine ⟨hP', ?_⟩
    rw [hv', hv, Finset.sum_range_succ, add_assoc]

/-- **Four positions at `X`**: from sums of six words, positions `4 j + e`, `e < 4`, of run `idx`
add their products, as the iteration's entries `laneTerms` from `64 idx + 4 j`, the sources plus
`4 j`. Their factors are words. -/
theorem qsRun_four {idx j : ℕ} {s0 : Fin 8 → ℕ → ℕ} (hs0 : ∀ m, Words 6 (s0 m))
    (hw : ∀ e < 4, ∀ m : Fin 8,
      Words 3 (laneTerms F a c t (64 * idx + 4 * j) ((roundSources idx).1 + 4 * j)
        ((roundSources idx).2 + 4 * j) e m).1 ∧
      Words 3 (laneTerms F a c t (64 * idx + 4 * j) ((roundSources idx).1 + 4 * j)
        ((roundSources idx).2 + 4 * j) e m).2) (m : Fin 8) :
    (∀ m', Words 6 ((List.range 4).foldl (fun s e ↦ qsBody F a c t idx s (4 * j + e)) s0 m')) ∧
      wordsAt 6 ((List.range 4).foldl (fun s e ↦ qsBody F a c t idx s (4 * j + e)) s0 m) x =
        wordsAt 6 (s0 m) x + ∑ e ∈ Finset.range 4,
          wordsAt 3 (laneTerms F a c t (64 * idx + 4 * j) ((roundSources idx).1 + 4 * j)
            ((roundSources idx).2 + 4 * j) e m).1 x *
          wordsAt 3 (laneTerms F a c t (64 * idx + 4 * j) ((roundSources idx).1 + 4 * j)
            ((roundSources idx).2 + 4 * j) e m).2 x := by
  refine foldl_poly (fun s ↦ ∀ m', Words 6 (s m')) (fun s ↦ wordsAt 6 (s m) x)
    (fun s e ↦ qsBody F a c t idx s (4 * j + e)) (fun e ↦
      wordsAt 3 (laneTerms F a c t (64 * idx + 4 * j) ((roundSources idx).1 + 4 * j)
        ((roundSources idx).2 + 4 * j) e m).1 x *
      wordsAt 3 (laneTerms F a c t (64 * idx + 4 * j) ((roundSources idx).1 + 4 * j)
        ((roundSources idx).2 + 4 * j) e m).2 x) 4 (fun s e he hs ↦ ?_) s0 hs0
  have h := fun m' ↦ hw e he m'
  have hl := fun m' ↦ congrFun (laneTerms_shift (F := F) (a := a) (c := c) (t := t) (64 * idx)
    (roundSources idx).1 (roundSources idx).2 (4 * j) e) m'
  have hs' : ∀ m', Words 6 (s m') := hs
  refine ⟨fun m' ↦ ?_, ?_⟩
  · show Words 6 (addMul 3 3
      (laneTerms F a c t (64 * idx) (roundSources idx).1 (roundSources idx).2 (4 * j + e) m').1
      (laneTerms F a c t (64 * idx) (roundSources idx).1 (roundSources idx).2 (4 * j + e) m').2
      (s m'))
    rw [← hl m']
    exact words_addMul (h m').1 (h m').2 (hs' m')
  · show wordsAt 6 (addMul 3 3
      (laneTerms F a c t (64 * idx) (roundSources idx).1 (roundSources idx).2 (4 * j + e) m).1
      (laneTerms F a c t (64 * idx) (roundSources idx).1 (roundSources idx).2 (4 * j + e) m).2
      (s m)) x = wordsAt 6 (s m) x + _
    rw [← hl m]
    exact wordsAt_addMul (by norm_num) (h m).1 (h m).2 (s m) x

/-- **The six words `b40` combines are the accumulator's polynomial.** -/
theorem wordsPoly_combW (acc : ℕ → Ymm) : wordsPoly 6 (combW acc) = accPoly acc := by
  simp only [wordsPoly, accPoly, Finset.sum_range_succ, Finset.sum_range_zero, combW,
    toPoly_ymmSum]
  norm_num
  simp only [toPoly_xor', toPoly_zero']
  ring

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
