module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Terms
public import ProverAsm.FieldE.Equiv

/-!
# The terms of the products of `F192`s

With the limbs of the elements `el 0`, `el 1`, ... as the named limbs (`limbN`: limb `k` of `el x` is `3 x + k`), `redT` are the terms of a limb of
the product of two sums of elements (`den_redT`) and `coefT` those of a word of its unreduced form (`den_coefT`).
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open ProverAsm.FieldE
open ProverAsm.Field.Lanes (pl ph red red_asm)

@[expose] public section

/-- Limb `k` of an element: `c0`, `c1`, else `c2`. -/
def limb (x : F192) (k : Nat) : BitVec 64 := if k = 0 then x.c0 else if k = 1 then x.c1 else x.c2

/-- The named limbs of the elements `el`. -/
def limbN (el : Nat → F192) (i : Nat) : BitVec 64 := limb (el (i / 3)) (i % 3)

/-- The sum of the elements `xs`. -/
def sumE (el : Nat → F192) (xs : List Nat) : F192 := xs.foldr (fun x acc ↦ (el x).add acc) ⟨0, 0, 0⟩

/-- Coefficient `k` of an unreduced element. -/
def coef (u : F192Unreduced) (k : Nat) : BitVec 128 := if k = 0 then u.d0 else if k = 1 then u.d1 else u.d2

/-- A double word's low word or its high one. -/
def half (h : Bool) (x : BitVec 128) : BitVec 64 := if h then (x >>> 64).setWidth 64 else x.setWidth 64

end

public section

variable {el : Nat → F192}

theorem limb_add (x y : F192) (k : Nat) : limb (x.add y) k = limb x k ^^^ limb y k := by
  unfold limb F192.add
  split
  · rfl
  · split <;> rfl

theorem xorN_limbs {k : Nat} (hk : k < 3) (xs : List Nat) : xorN (limbN el) (limbs xs k) = limb (sumE el xs) k := by
  induction xs with
  | nil => unfold limb sumE; split <;> [rfl; (split <;> rfl)]
  | cons x xs ih =>
    show limbN el (3 * x + k) ^^^ xorN (limbN el) (limbs xs k) = limb ((el x).add (sumE el xs)) k
    rw [ih, limb_add]
    unfold limbN
    rw [show (3 * x + k) / 3 = x by omega, show (3 * x + k) % 3 = k by omega]

theorem half_xor (h : Bool) (x y : BitVec 128) : half h (x ^^^ y) = half h x ^^^ half h y := by
  cases h
  · show BitVec.setWidth 64 (x ^^^ y) = BitVec.setWidth 64 x ^^^ BitVec.setWidth 64 y
    exact BitVec.setWidth_xor
  · simp only [half, ite_true, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

theorem half_clmul (h : Bool) (x y : BitVec 64) : half h (BitVec.clmul x y) = wd h x y := by cases h <;> rfl

theorem den_coefT (h : Bool) (xs ys : List Nat) {k : Nat} (hk : k < 3) :
    den (limbN el) (coefT h xs ys k) = half h (coef (mulUnreduced (sumE el xs) (sumE el ys)) k) := by
  rw [mulUnreduced_eq]
  interval_cases k <;>
    simp only [coefT, coef, den_addT, den_prodT, xorN_append, xorN_limbs, half_xor, half_clmul, limb, Nat.reduceLT, Nat.reduceEqDiff,
      one_ne_zero, ite_true, ite_false] <;>
    ac_rfl

theorem den_map_op {b : Nat → BitVec 64} (k : Nat) (l : List Term) (h : l.all (fun t ↦ t.1 = 0) = true) :
    den b (l.map fun t ↦ (k, t.2)) = opV k (den b l) := by
  induction l with
  | nil => exact (opV_zero k).symm
  | cons t l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, den_cons, den_cons, ih h.2, opV_xor, of_decide_eq_true h.1]
    simp [opV]

/-- Terms under no map. -/
def plain (l : List Term) : Prop := l.all (fun t ↦ t.1 = 0) = true

theorem plain_iff {l : List Term} : plain l ↔ ∀ t ∈ l, t.1 = 0 := by simp [plain]

theorem mem_ins {t u : Term} : ∀ {l : List Term}, u ∈ ins t l → u = t ∨ u ∈ l
  | [], h => .inl (List.mem_singleton.mp h)
  | v :: l, h => by
    unfold ins at h
    split at h
    · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr List.mem_cons_self
      · exact (mem_ins h).imp_right (List.mem_cons_of_mem _)

theorem mem_foldr_ins {u : Term} {l l' : List Term} (h : u ∈ l.foldr ins l') : u ∈ l ∨ u ∈ l' := by
  induction l with
  | nil => exact .inr h
  | cons t l ih =>
    rcases mem_ins h with rfl | h
    · exact .inl List.mem_cons_self
    · exact (ih h).imp_left (List.mem_cons_of_mem _)

theorem plain_addT {l l' : List Term} (h : plain l) (h' : plain l') : plain (addT l l') :=
  plain_iff.mpr fun t ht ↦ (mem_foldr_ins ht).elim (plain_iff.mp h t) (plain_iff.mp h' t)

theorem plain_prodT (h : Bool) (p q : List Nat) : plain (prodT h p q) := plain_iff.mpr fun t ht ↦ by
  rcases mem_foldr_ins ht with ht | ht
  · obtain ⟨i, -, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    rfl
  · cases ht

theorem plain_coefT (h : Bool) (xs ys : List Nat) (k : Nat) : plain (coefT h xs ys k) := by
  unfold coefT
  split <;> repeat first | exact plain_prodT _ _ _ | apply plain_addT

theorem limb_mul (x y : F192) {k : Nat} (hk : k < 3) :
    limb (mul x y) k = red (half false (coef (mulUnreduced x y) k)) (half true (coef (mulUnreduced x y) k)) := by
  have e : ∀ p : BitVec 128, ProverAsm.Field.reduce p = red (half false p) (half true p) := ProverAsm.Field.reduce_eq
  unfold mul
  rw [F192Unreduced.reduce_eq]
  interval_cases k <;> exact e _

theorem den_redT (xs ys : List Nat) {k : Nat} (hk : k < 3) :
    den (limbN el) (redT xs ys k) = limb (mul (sumE el xs) (sumE el ys)) k := by
  rw [limb_mul _ _ hk, red_asm, ← den_coefT false xs ys hk, ← den_coefT true xs ys hk]
  have hp := plain_coefT true xs ys k
  simp only [redT, den_append, den_map_op _ _ hp, add_self_shl]
  have e4 : ∀ x : BitVec 64, opV 4 x = x <<< 1 <<< 3 := fun x ↦ by rw [← BitVec.shiftLeft_add]; rfl
  have e65 : ∀ x : BitVec 64, opV 65 x = ProverAsm.Field.Lanes.spill (x >>> 60) := fun x ↦ rfl
  rw [e4, e65, show ∀ x : BitVec 64, opV 1 x = x <<< 1 from fun _ ↦ rfl, show ∀ x : BitVec 64, opV 3 x = x <<< 3 from fun _ ↦ rfl,
    BitVec.shiftLeft_xor_distrib]
  ac_rfl

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
