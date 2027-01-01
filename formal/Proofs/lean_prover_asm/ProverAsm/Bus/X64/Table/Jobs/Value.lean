module

public import ProverAsm.Bus.X64.Table.Jobs.BlockStep
import Mathlib.Tactic.Ring

/-!
# The job of `table_sumcheck::fold_and_message`: what a task adds is the model's

`task_value`: the accumulators after a task's blocks, reduced, are those before it plus `foldTaskValue`.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime ProverAsm.Model.Table

public section

theorem toE_foldE (a a' r : Nat → F192) (l : Nat) : (foldE a a' r l).toE = (a l).toE + ((a l).toE + (a' l).toE) * (r l).toE := by
  unfold foldE
  rw [toE_add, toE_mul, toE_add]

theorem toE_mulU (a b : F192) : (mulUnreduced a b).reduce.toE = a.toE * b.toE := toE_mul a b

theorem toE_zeroU : (⟨0, 0, 0⟩ : F192Unreduced).reduce.toE = 0 := by
  have h := toE_reduce_xor ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
  have e : (⟨0, 0, 0⟩ : F192Unreduced).xor ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := rfl
  rw [e] at h
  exact left_eq_add.1 h

/-- The model's loop over a block's groups. -/
theorem groups_value {one : Bool} {FA FB : Nat → Nat → F192} {lo hi : Nat → Vec8} {l m : Nat} (hA : ∀ c < 1 + 2 * m, (FA c l).toE = lo c l) (hB : ∀ c < 1 + 2 * m, (FB c l).toE = hi c l) :
    ∀ n ≤ m, let p := (List.range n).foldl (fun (es : Vec8 × Vec8) i ↦
      let g := 1 + 2 * i
      (fun l ↦ es.1 l + (if one then hi else lo) g l * (if one then hi else lo) (g + 1) l, fun l ↦ es.2 l + (lo g l + hi g l) * (lo (g + 1) l + hi (g + 1) l))) (zero8, zero8)
    (accU (endT one FA FB) n l).reduce.toE = p.1 l ∧ (accU (slopeT FA FB) n l).reduce.toE = p.2 l := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨toE_zeroU, toE_zeroU⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have a1 := hA (1 + 2 * n) (by omega)
    have a2 := hA (2 + 2 * n) (by omega)
    have b1 := hB (1 + 2 * n) (by omega)
    have b2 := hB (2 + 2 * n) (by omega)
    rw [show 2 + 2 * n = 1 + 2 * n + 1 by omega] at a2 b2
    refine ⟨?_, ?_⟩
    · show ((accU (endT one FA FB) n l).xor (endT one FA FB n l)).reduce.toE = _
      rw [toE_reduce_xor, h1]
      unfold endT
      rw [toE_mulU, show 2 + 2 * n = 1 + 2 * n + 1 by omega]
      cases one
      · simp only [Bool.false_eq_true, ite_false, a1, a2]
      · simp only [ite_true, b1, b2]
    · show ((accU (slopeT FA FB) n l).xor (slopeT FA FB n l)).reduce.toE = _
      rw [toE_reduce_xor, h2]
      unfold slopeT
      rw [toE_mulU, show 2 + 2 * n = 1 + 2 * n + 1 by omega, toE_add, toE_add, a1, a2, b1, b2]

/-- **A block's terms are the model's.** -/
theorem block_value {one : Bool} {FA FB : Nat → Nat → F192} {lo hi : Nat → Vec8} {eq : Vec8} {fq : Nat → F192} {l m : Nat} (hA : ∀ c < 1 + 2 * m, (FA c l).toE = lo c l)
    (hB : ∀ c < 1 + 2 * m, (FB c l).toE = hi c l) (hq : (fq l).toE = eq l) (acc : Vec8 × Vec8) :
    acc.1 l + (termA one FA FB m fq l).reduce.toE = (blockMessage (1 + 2 * m) lo hi eq one acc).1 l ∧
      acc.2 l + (termB FA FB m fq l).reduce.toE = (blockMessage (1 + 2 * m) lo hi eq one acc).2 l := by
  obtain ⟨h1, h2⟩ := groups_value (one := one) hA hB m (Nat.le_refl _)
  unfold termA termB blockMessage
  rw [toE_mulU, toE_mulU, toE_add, h1, h2, hq, show (1 + 2 * m - 1) / 2 = m by omega]
  have a0 := hA 0 (by omega)
  have b0 := hB 0 (by omega)
  refine ⟨?_, rfl⟩
  cases one
  · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
    rw [a0, add_comm (lo 0 l)]
  · simp only [ite_true] at h1 ⊢
    rw [b0, add_comm (hi 0 l)]

/-- **A task's terms are the model's.** -/
theorem task_value {y : Tk} {fa fb ga gb : Nat → Nat → F192} {fr : Nat → F192} {fq : Nat → Nat → F192} {s : Summand} {state : State} {r : E} {blocks : Nat} {eqr : Array E} (hw : y.w = 1 + 2 * y.m)
    (hs : s.width = y.w) {l : Nat} (hA : ∀ v < y.nb * y.w, (foldE (fa v) (ga v) fr l).toE = state (y.t0 * y.w + v) l + (state (y.t0 * y.w + v) l + state (y.t0 * y.w + v + 2 * blocks * y.w) l) * r)
    (hB : ∀ v < y.nb * y.w, (foldE (fb v) (gb v) fr l).toE = state ((blocks + y.t0) * y.w + v) l + (state ((blocks + y.t0) * y.w + v) l + state ((blocks + y.t0) * y.w + v + 2 * blocks * y.w) l) * r)
    (hq : ∀ kk < y.nb, (fq kk l).toE = loadE eqr (8 * (y.t0 + kk)) l) {uA uB : Nat → F192Unreduced} {acc : Vec8 × Vec8} (h1 : (uA l).reduce.toE = acc.1 l) (h2 : (uB l).reduce.toE = acc.2 l) :
    ∀ n ≤ y.nb, let p := (List.range' y.t0 n).foldl (fun acc k ↦ foldBlock s state r blocks eqr y.one k acc) acc
      (accF uA (y.tA fa fb ga gb fr fq) n l).reduce.toE = p.1 l ∧ (accF uB (y.tB fa fb ga gb fr fq) n l).reduce.toE = p.2 l := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨h1, h2⟩
  | succ n ih =>
    intro hn
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hkn : n * y.w + y.w ≤ y.nb * y.w := by
      have := Nat.mul_le_mul_right y.w (show n + 1 ≤ y.nb by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    simp only [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    obtain ⟨b1, b2⟩ := block_value (one := y.one) (FA := blkF fa ga fr y.w n) (FB := blkF fb gb fr y.w n) (m := y.m) (fq := fq n) (l := l) (eq := loadE eqr (8 * (y.t0 + n)))
      (lo := fun c l ↦ state ((y.t0 + n) * y.w + c) l + (state ((y.t0 + n) * y.w + c) l + state ((y.t0 + n) * y.w + c + 2 * blocks * y.w) l) * r)
      (hi := fun c l ↦ state ((blocks + (y.t0 + n)) * y.w + c) l + (state ((blocks + (y.t0 + n)) * y.w + c) l + state ((blocks + (y.t0 + n)) * y.w + c + 2 * blocks * y.w) l) * r)
      (fun c hc ↦ by
        have := hA (n * y.w + c) (by omega)
        rwa [show y.t0 * y.w + (n * y.w + c) = (y.t0 + n) * y.w + c by ring] at this)
      (fun c hc ↦ by
        have := hB (n * y.w + c) (by omega)
        rwa [show (blocks + y.t0) * y.w + (n * y.w + c) = (blocks + (y.t0 + n)) * y.w + c by ring] at this)
      (hq n (by omega)) ((List.range' y.t0 n).foldl (fun acc k ↦ foldBlock s state r blocks eqr y.one k acc) acc)
    rw [← hw] at b1 b2
    refine ⟨((toE_reduce_xor _ _).trans ((congrArg (· + _) i1).trans b1)).trans ?_, ((toE_reduce_xor _ _).trans ((congrArg (· + _) i2).trans b2)).trans ?_⟩ <;> simp only [foldBlock, hs]

end

end ProverAsm.Bus.X64.Table.Fold
