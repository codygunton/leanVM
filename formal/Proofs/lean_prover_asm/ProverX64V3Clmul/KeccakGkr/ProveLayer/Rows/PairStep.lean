module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Words
public import ProverAsm.Model.KeccakGkr.Layer.Local
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairWalks

/-!
# The position rounds of `prove_layer`: one pair of table entries adds its four coefficients (x86-64)

- `elP g`: the elements whose limbs are the cuts' ghosts, and those that the code computes from them; `den_D`: the names' terms are right;
- `sums_step`: the sums after the pair's code are the sums before it and the pair's coefficients (`localPair`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.FieldE (F192 mul F192.toE toE_mul toE_add)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry localPair)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open LeanVM.Parameters

@[expose] public section

/-- **The elements of a pair's code**, by the names of `D`. -/
def elP (g : Nat → BitVec 64) (i : Nat) : F192 :=
  match i with
  | 24 => (mul (inG g 8) (inG g 1)).add (mul ((inG g 2).add (inG g 8)) (inG g 3))
  | 25 => (mul (inG g 8) ((inG g 1).add (inG g 5))).add
      ((mul ((inG g 2).add (inG g 8)) ((inG g 3).add (inG g 7))).add (mul ((inG g 2).add (inG g 6)) (inG g 3)))
  | 26 => mul ((inG g 2).add (inG g 6)) ((inG g 3).add (inG g 7))
  | 27 => (inG g 2).add (inG g 8)
  | 28 => (inG g 1).add (inG g 5)
  | 29 => (inG g 3).add (inG g 7)
  | 30 => (inG g 2).add (inG g 6)
  | 31 => (inG g 0).add (inG g 4)
  | i => inG g i

/-- The pair's coefficient `j`. -/
def coP (g : Nat → BitVec 64) (j : Nat) : F192 :=
  match j with
  | 0 => mul (elP g 0) (elP g 24)
  | 1 => (mul (elP g 0) (elP g 25)).add (mul (elP g 31) (elP g 24))
  | 2 => (mul (elP g 0) (elP g 26)).add (mul (elP g 31) (elP g 25))
  | _ => mul (elP g 31) (elP g 26)

end

public section

variable {g : Nat → BitVec 64}

theorem den_one (b : Nat → BitVec 64) (i : Nat) : den b [(0, .v i)] = b i := by rw [den_v]; exact BitVec.xor_zero

/-- Limb `k` of element `q`. -/
theorem limb_el (el : Nat → F192) {i q : Nat} (h : i / 3 = q) : limbN el i = limb (el q) (i % 3) := by unfold limbN; rw [h]

/-- **The names' terms are the names'.** -/
theorem den_D (g : Nat → BitVec 64) (i : Nat) : den (limbN (elP g)) (D i) = limbN (elP g) i := by
  have hk : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have two : ∀ a b, den (limbN (elP g)) [(0, .v (3 * a + i % 3)), (0, .v (3 * b + i % 3))] = limb ((elP g a).add (elP g b)) (i % 3) := fun a b ↦ by
    rw [den_v, den_one, limbN_at _ hk, limbN_at _ hk, ← limb_add]
  unfold D
  split
  · rename_i h; rw [den_append, den_redT _ _ hk, den_redT _ _ hk, ← limb_add, limb_el _ h]; simp only [sumE_one]; rfl
  · rename_i h; rw [den_append, den_append, den_redT _ _ hk, den_redT _ _ hk, den_redT _ _ hk, ← limb_add, ← limb_add, limb_el _ h]; simp only [sumE_one]; rfl
  · rename_i h; rw [den_redT _ _ hk, limb_el _ h]; simp only [sumE_one]; rfl
  · rename_i h; rw [limb_el _ h]; exact two 2 8
  · rename_i h; rw [limb_el _ h]; exact two 1 5
  · rename_i h; rw [limb_el _ h]; exact two 3 7
  · rename_i h; rw [limb_el _ h]; exact two 2 6
  · rename_i h; rw [limb_el _ h]; have := two 0 4; rw [Nat.mul_zero, Nat.zero_add] at this; exact this
  · exact den_one _ _

/-- The ghosts of the inputs are the named limbs. -/
theorem limbN_in (g : Nat → BitVec 64) {i : Nat} (hi : i < 72) : limbN (elP g) i = g (100 + i) := by
  have e : elP g (i / 3) = inG g (i / 3) := by
    unfold elP
    split <;> first | omega | rfl
  unfold limbN limb
  rw [e]
  unfold inG
  split
  · exact congrArg g (show 100 + 3 * (i / 3) = 100 + i by omega)
  · split
    · exact congrArg g (show 101 + 3 * (i / 3) = 100 + i by omega)
    · exact congrArg g (show 102 + 3 * (i / 3) = 100 + i by omega)

/-- At the code's start the ghosts are the names' own. -/
theorem look_nil {g : Nat → BitVec 64} : ∀ j l, look [] j = some l → g j = den (limbN (elP g)) l := fun j l hj ↦ by
  unfold look at hj
  split at hj
  · rename_i hc
    cases hj
    rw [den_one, limbN_in g (by omega)]
    exact congrArg g (by omega)
  · cases hj

/-- The value of `sumT`. -/
theorem den_sumT {i : Nat} (hi : i < 12) : den (limbN (elP g)) (sumT i) = limb ((inG g (20 + i / 3)).add (coP g (i / 3))) (i % 3) := by
  have hk : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have h0 : limbN (elP g) (60 + i) = limb (inG g (20 + i / 3)) (i % 3) := by
    have e : (60 + i) / 3 = 20 + i / 3 := by omega
    have e2 : (60 + i) % 3 = i % 3 := by omega
    unfold limbN
    rw [e, e2]
    have : i / 3 < 4 := by omega
    interval_cases i / 3 <;> rfl
  unfold sumT
  rw [den_v, h0, limb_add]
  congr 1
  have hq : i / 3 < 4 := by omega
  interval_cases i / 3
  · show den _ (redT [0] [24] (i % 3)) = _
    rw [den_redT _ _ hk]; simp only [sumE_one]; rfl
  · show den _ (redT [0] [25] (i % 3) ++ redT [31] [24] (i % 3)) = _
    rw [den_append, den_redT _ _ hk, den_redT _ _ hk, ← limb_add]; simp only [sumE_one]; rfl
  · show den _ (redT [0] [26] (i % 3) ++ redT [31] [25] (i % 3)) = _
    rw [den_append, den_redT _ _ hk, den_redT _ _ hk, ← limb_add]; simp only [sumE_one]; rfl
  · show den _ (redT [31] [26] (i % 3)) = _
    rw [den_redT _ _ hk]; simp only [sumE_one]; rfl

/-- **The sums' words after a pair**, by the check of the last edge. -/
theorem sums_ghost [Kraken.Labels] {env : Env} {σ : List (Nat × Sym)} {e : Tab} (h : sumsOk σ e = true)
    (ht : ∀ j l, look e j = some l → env.vars j = den (limbN (elP g)) l) {i : Nat} (hi : i < 12) :
    gOf σ env (160 + i) = limb ((inG g (20 + i / 3)).add (coP g (i / 3))) (i % 3) := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  split at this
  · rename_i l hl
    rw [← den_sumT hi, ← sameT_sound (den_D g) this]
    exact nf_sound ht hl
  · cases this

/-- The sums after a pair, as elements. -/
theorem sums_step [Kraken.Labels] {env : Env} {σ : List (Nat × Sym)} {e : Tab} (h : sumsOk σ e = true)
    (ht : ∀ j l, look e j = some l → env.vars j = den (limbN (elP g)) l) {j : Nat} (hj : j < 4) :
    inG (gOf σ env) (20 + j) = (inG g (20 + j)).add (coP g j) := by
  have e : ∀ k < 3, gOf σ env (100 + 3 * (20 + j) + k) = limb ((inG g (20 + j)).add (coP g j)) k := fun k hk ↦ by
    have := sums_ghost (g := g) h ht (i := 3 * j + k) (by omega)
    rw [show (3 * j + k) / 3 = j by omega, show (3 * j + k) % 3 = k by omega, show 160 + (3 * j + k) = 100 + 3 * (20 + j) + k by omega] at this
    exact this
  show (⟨gOf σ env (100 + 3 * (20 + j)), gOf σ env (101 + 3 * (20 + j)), gOf σ env (102 + 3 * (20 + j))⟩ : F192) = _
  rw [show 101 + 3 * (20 + j) = 100 + 3 * (20 + j) + 1 by omega, show 102 + 3 * (20 + j) = 100 + 3 * (20 + j) + 2 by omega]
  exact congr (congr (congrArg F192.mk (e 0 (by decide))) (e 1 (by decide))) (e 2 (by decide))

/-- **The pair's coefficients are the model's.** -/
theorem coP_eq {κ : E} {lo hi : LocalEntry} (h0 : inG g 0 = toF lo.w) (h1 : inG g 1 = toF lo.t0) (h2 : inG g 2 = toF lo.t1) (h3 : inG g 3 = toF lo.t2)
    (h4 : inG g 4 = toF hi.w) (h5 : inG g 5 = toF hi.t0) (h6 : inG g 6 = toF hi.t1) (h7 : inG g 7 = toF hi.t2) (h8 : inG g 8 = toF κ) {j : Nat} (hj : j < 4) :
    (coP g j).toE = (localPair κ lo hi).getD j 0 := by
  have e0 : elP g 0 = toF lo.w := h0
  have e24 : (elP g 24).toE = κ * lo.t0 + (κ + lo.t1) * lo.t2 := by
    show ((mul (inG g 8) (inG g 1)).add (mul ((inG g 2).add (inG g 8)) (inG g 3))).toE = _
    rw [h1, h2, h3, h8]; simp only [toE_add, toE_mul, ProverAsm.Model.KeccakGkr.Callees.toE_toF]; ring
  have e25 : (elP g 25).toE = κ * (lo.t0 + hi.t0) + (κ + lo.t1) * (lo.t2 + hi.t2) + (lo.t1 + hi.t1) * lo.t2 := by
    show ((mul (inG g 8) ((inG g 1).add (inG g 5))).add ((mul ((inG g 2).add (inG g 8)) ((inG g 3).add (inG g 7))).add (mul ((inG g 2).add (inG g 6)) (inG g 3)))).toE = _
    rw [h1, h2, h3, h5, h6, h7, h8]; simp only [toE_add, toE_mul, ProverAsm.Model.KeccakGkr.Callees.toE_toF]; ring
  have e26 : (elP g 26).toE = (lo.t1 + hi.t1) * (lo.t2 + hi.t2) := by
    show (mul ((inG g 2).add (inG g 6)) ((inG g 3).add (inG g 7))).toE = _
    rw [h2, h3, h6, h7]; simp only [toE_add, toE_mul, ProverAsm.Model.KeccakGkr.Callees.toE_toF]
  have e31 : (elP g 31).toE = lo.w + hi.w := by
    show ((inG g 0).add (inG g 4)).toE = _
    rw [h0, h4]; simp only [toE_add, ProverAsm.Model.KeccakGkr.Callees.toE_toF]
  interval_cases j
  · show (mul (elP g 0) (elP g 24)).toE = lo.w * _
    rw [toE_mul, e24, e0]; rfl
  · show ((mul (elP g 0) (elP g 25)).add (mul (elP g 31) (elP g 24))).toE = lo.w * _ + (lo.w + hi.w) * _
    rw [toE_add, toE_mul, toE_mul, e24, e25, e31, e0]; rfl
  · show ((mul (elP g 0) (elP g 26)).add (mul (elP g 31) (elP g 25))).toE = lo.w * _ + (lo.w + hi.w) * _
    rw [toE_add, toE_mul, toE_mul, e26, e25, e31, e0]; rfl
  · show (mul (elP g 31) (elP g 26)).toE = (lo.w + hi.w) * _
    rw [toE_mul, e26, e31]

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Pair
