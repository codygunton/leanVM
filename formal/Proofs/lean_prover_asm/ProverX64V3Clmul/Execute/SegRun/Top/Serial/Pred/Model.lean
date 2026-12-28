module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.DropPred
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.E3Facts

/-!
# `segments::run`'s serial part (x86-64): `predict`'s loop in the model

- `predTo_succ`, `predTo_none`, `predTo_all`: the offsets below `o`, one more, a refusal stays, all of them;
- `off_…`: `predictOffset`'s cases, in the code's order;
- `PredM.none`, `PredM.unq`, `PredM.checks`: what the pass does with `None`, an unqualified prediction, a qualified one.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments

public section

variable [Kraken.Labels] {c : Ctx} {X : PredX} {a1 a2 : Start} {o : Nat}

omit [Kraken.Labels] in
theorem predTo_succ : predTo X a1 a2 (o + 1) = (predTo X a1 a2 o).bind fun args ↦
    (predictOffset X.u.1 a1 a2 X.f1 o).map fun a ↦ args ++ a.toList := by
  unfold predTo
  rw [List.range_succ, List.foldl_append]
  rfl

omit [Kraken.Labels] in
/-- An offset that refuses. -/
theorem predTo_stop (h : predictOffset X.u.1 a1 a2 X.f1 o = none) : predTo X a1 a2 (o + 1) = none := by
  rw [predTo_succ, h]
  cases predTo X a1 a2 o <;> rfl

omit [Kraken.Labels] in
/-- An offset passed over. -/
theorem predTo_skip {a : List Arg} (h : predTo X a1 a2 o = some a)
    (h' : predictOffset X.u.1 a1 a2 X.f1 o = some none) : predTo X a1 a2 (o + 1) = some a := by
  rw [predTo_succ, h, h']
  simp

omit [Kraken.Labels] in
/-- An offset that gives an argument. -/
theorem predTo_push {a : List Arg} {x : Arg} (h : predTo X a1 a2 o = some a)
    (h' : predictOffset X.u.1 a1 a2 X.f1 o = some (some x)) : predTo X a1 a2 (o + 1) = some (a ++ [x]) := by
  rw [predTo_succ, h, h']
  simp

omit [Kraken.Labels] in
/-- A refusal stays. -/
theorem predTo_none (h : predTo X a1 a2 o = none) {k : Nat} (hk : o ≤ k) : predTo X a1 a2 k = none := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [predTo_succ, ih]; rfl

/-! ## One offset -/

section
omit [Kraken.Labels]
variable {m : ProverAsm.Model.Execute.Mem GPow} {f1 : List Cell} {k1 k2 : Cell}

/-- The offset holds an argument of the loop. -/
@[expose] def isArg (k1 k2 : Cell) : Prop := k1.state = .written ∧ k2.state = .written ∧ k1.count = k2.count

/-- An argument: the ratio decides. -/
theorem off_arg (h1 : f1.getD o Cell.unwritten = k1) (h2 : m.cells (a2.fp + o) = k2) (h : isArg k1 k2) :
    predictOffset m a1 a2 f1 o = predictOffset.ratio k1 k2 o := by
  obtain ⟨e1, e2, e3⟩ := h
  unfold predictOffset
  simp only [h1, h2]
  simp [touched, e1, e2, e3]

/-- No argument, below `LOW`: passed over. -/
theorem off_low (h1 : f1.getD o Cell.unwritten = k1) (h2 : m.cells (a2.fp + o) = k2) (h : ¬ isArg k1 k2)
    (hl : a1.fp + o < lowCell) : predictOffset m a1 a2 f1 o = some none := by
  unfold isArg at h
  unfold predictOffset
  simp only [h1, h2, hl, ↓reduceIte]
  by_cases e1 : k1.state = .written <;> by_cases e2 : k2.state = .written <;>
    by_cases e3 : k1.count = k2.count <;> simp_all

/-- No argument, both cells untouched, from `LOW` on: passed over. -/
theorem off_skip (h1 : f1.getD o Cell.unwritten = k1) (h2 : m.cells (a2.fp + o) = k2)
    (hl : ¬ a1.fp + o < lowCell) (t1 : touched k1 = false) (t2 : touched k2 = false) :
    predictOffset m a1 a2 f1 o = some none := by
  unfold predictOffset
  simp only [h1, h2, hl, ↓reduceIte, t1, t2]
  simp

/-- No argument, a touched cell, from `LOW` on: refused. -/
theorem off_none (h1 : f1.getD o Cell.unwritten = k1) (h2 : m.cells (a2.fp + o) = k2) (h : ¬ isArg k1 k2)
    (hl : ¬ a1.fp + o < lowCell) (t : touched k1 = true ∨ touched k2 = true) :
    predictOffset m a1 a2 f1 o = none := by
  unfold isArg at h
  unfold predictOffset
  simp only [h1, h2, hl, ↓reduceIte]
  cases e1 : touched k1 <;> cases e2 : touched k2 <;>
    by_cases s1 : k1.state = .written <;> by_cases s2 : k2.state = .written <;>
    by_cases s3 : k1.count = k2.count <;> simp_all

/-- The ratio's cases. -/
theorem ratio_one (h : k1.word = k2.word) : predictOffset.ratio k1 k2 o = some (some (o, k2, 1)) := by
  unfold predictOffset.ratio; simp [h]

theorem ratio_zero (h : k1.word ≠ k2.word) (h0 : k1.word = 0) : predictOffset.ratio k1 k2 o = none := by
  unfold predictOffset.ratio; rw [ite_eq_right h, ite_eq_left h0]

theorem ratio_inv (h : k1.word ≠ k2.word) (h0 : k1.word ≠ 0) :
    predictOffset.ratio k1 k2 o = (asBase (k2.word * k1.word⁻¹)).map fun r ↦ some (o, k2, r) := by
  unfold predictOffset.ratio; simp only [h, h0, ↓reduceIte]

end

/-! ## The pass -/

section
variable (h : PredM c X)
include h

/-- Every offset. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredM.all : (execDriver c.plan).predictArgs X.u (X.at1 c) X.f1 (X.at2 c) =
    predTo X (X.at1 c) (X.at2 c) X.f1.length := by
  rw [h.f1Len]
  rfl

theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredM.predict_eq : predict X.y.2.1.pc X.ms (X.at1 c) X.f1.length ((execDriver c.plan).startOf X.u)
    ((execDriver c.plan).predictArgs X.u (X.at1 c) X.f1 ((execDriver c.plan).startOf X.u)) =
      (predTo X (X.at1 c) (X.at2 c) X.f1.length).map (X.pred c) := by
  rw [← h.all]
  exact h.tests _

/-- **`None`**: the pass ends with `continue 'loops` from iteration 2. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredM.none (hn : predTo X (X.at1 c) (X.at2 c) o = .none) (ho : o ≤ X.f1.length) :
    prep (execDriver c.plan) c.threads X.y (.exit (.cont X.u)) :=
  h.rest _ (kAt2_none (by rw [h.predict_eq, predTo_none hn ho]; rfl))

/-- **A prediction that does not qualify.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredM.unq {a : List Arg} (ha : predTo X (X.at1 c) (X.at2 c) X.f1.length = some a)
    (hq : qualifies (X.pred c a) X.n X.y.2.1.nextFree ((X.at1 c).nextFree - X.y.2.1.nextFree)
      (segmentCount X.n c.threads) (execDriver (T := GPow) c.plan).maxCells = false) :
    prep (execDriver c.plan) c.threads X.y (.exit (.cont X.u)) :=
  h.rest _ (kAt2_unq (by rw [h.predict_eq, ha]; rfl) hq)

/-- **A prediction that qualifies**: the checks from iteration 3 on. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredM.checks {a : List Arg} (ha : predTo X (X.at1 c) (X.at2 c) X.f1.length = some a)
    (hq : qualifies (X.pred c a) X.n X.y.2.1.nextFree ((X.at1 c).nextFree - X.y.2.1.nextFree)
      (segmentCount X.n c.threads) (execDriver (T := GPow) c.plan).maxCells = true) :
    ∀ q, checks (execDriver c.plan) (X.pred c a) (kReady (execDriver c.plan) c.threads X.n (X.pred c a))
      (List.range' 3 (firstIter + 1 - 3)) X.u q → prep (execDriver c.plan) c.threads X.y q :=
  fun q hc ↦ h.rest q (kAt2_checks (by rw [h.predict_eq, ha]; rfl) hq hc)

/-- **Back to the loop's head from iteration 2.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredM.back (hp : prep (execDriver c.plan) c.threads X.y (.exit (.cont X.u))) :
    Cont c X.u ∧ ContE c X.u X.es' :=
  ⟨cont_of_prep c h.cont h.walk hp, h.rows.contE h.walk hp⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
