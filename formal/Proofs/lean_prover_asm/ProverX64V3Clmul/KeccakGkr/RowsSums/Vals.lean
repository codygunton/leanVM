module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.TermsSpec
public import Elf.X64.Sym.Cfg.Cut

/-!
# The words of the rows and of the sums

- `rowW`, `accW`: the words of a row and of the sums, whose bytes are `rowByte` and `sumsByte`;
- `accT`: the terms of the sums' words after a pair of rows (`den_accT`), the rows' elements named; `sameT`: two lists of terms have one value;
- `outC`: the check that a table's ghosts hold the rows' and the new sums' words (`outC_rows`, `outC_acc`).
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE

@[expose] public section

/-- Word `i < 12` of a row. -/
def rowW (r : Row) (i : Nat) : BitVec 64 := limb (r ⟨i / 3 % 4, Nat.mod_lt _ (by decide)⟩) (i % 3)

/-- Word `i < 12` of the sums: the coefficients of the sum at `0`, then of that at infinity, each low word first. -/
def accW (s : Sums) (i : Nat) : BitVec 64 := half (decide (i % 2 = 1)) (coef (if i < 6 then s.1 else s.2) (i % 6 / 2))

/-- The row of the elements named `r`. -/
def rowOf (el : Nat → F192) (r : List Nat) : Row := fun k ↦ el (r.getD k.val 0)

/-- The terms of the sums' word `i` after the rows named `r`, `s`: the names `60 + i` are the words before. -/
def accT (r s : List Nat) (i : Nat) : List Term :=
  let h := decide (i % 2 = 1)
  let k := i % 6 / 2
  let a := fun j ↦ if i < 6 then [r.getD j 0] else [r.getD j 0, s.getD j 0]
  addT (coefT h (a 0) (a 2) k) (addT (coefT h (a 1) (a 3) k) [(0, .v (60 + i))])

/-- Two lists of terms have one value, by their names or by the names' terms. -/
def sameT (D : Nat → List Term) (l l' : List Term) : Bool := decide (addT l l' = []) || decide (addT (expandT D l) (expandT D l') = [])

/-- The ghosts `gr` hold the words of the rows named `rs`, and `ga` the sums' new words. -/
def outC (D : Nat → List Term) (e : Tab) (rs : List (List Nat)) (gr ga : Nat → Nat) : Bool :=
  (List.range (12 * rs.length)).all (fun i ↦ match look e (gr i) with
    | some l => sameT D l [(0, .v (3 * (rs.getD (i / 12) []).getD (i % 12 / 3) 0 + i % 3))]
    | none => false) &&
  (rs.length != 2 || (List.range 12).all fun i ↦ match look e (ga i) with
    | some l => sameT D l (accT (rs.getD 0 []) (rs.getD 1 []) i)
    | none => false)

end

public section

variable {el : Nat → F192}

theorem sameT_sound {b : Nat → BitVec 64} {D : Nat → List Term} (hD : ∀ i, den b (D i) = b i) {l l' : List Term} (h : sameT D l l' = true) :
    den b l = den b l' := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact eq_of_addT (of_decide_eq_true h)
  · rw [← den_expandT hD l, ← den_expandT hD l']
    exact eq_of_addT (of_decide_eq_true h)

theorem add_zeroE (x : F192) : x.add ⟨0, 0, 0⟩ = x := by
  obtain ⟨a, b, c⟩ := x
  simp only [F192.add]
  congr 1 <;> exact BitVec.xor_zero

theorem sumE_one (i : Nat) : sumE el [i] = el i := add_zeroE _

theorem sumE_two (i j : Nat) : sumE el [i, j] = (el i).add (el j) := congrArg _ (add_zeroE _)

theorem coef_xor (u v : F192Unreduced) (k : Nat) : coef (u.xor v) k = coef u k ^^^ coef v k := by
  unfold coef F192Unreduced.xor
  split
  · rfl
  · split <;> rfl

theorem den_accT {acc : Sums} (hw : ∀ i < 12, limbN el (60 + i) = accW acc i) (r s : List Nat) {i : Nat} (hi : i < 12) :
    den (limbN el) (accT r s i) = accW (pairStep acc (rowOf el r) (rowOf el s)) i := by
  have hk : i % 6 / 2 < 3 := by omega
  have e0 : den (limbN el) [(0, .v (60 + i))] = accW acc i := by
    rw [← hw i hi]
    simp [den, opV, Atom.val]
  unfold accT accW pairStep
  simp only [den_addT, den_coefT _ _ _ hk, e0]
  unfold accW
  by_cases h : i < 6
  · simp only [h, ite_true, coef_xor, half_xor, sumE_one, rowOf]
    show half _ (coef (mulUnreduced (el (r.getD 0 0)) (el (r.getD 2 0))) _) ^^^ (half _ (coef (mulUnreduced (el (r.getD 1 0)) (el (r.getD 3 0))) _) ^^^ _) =
      _ ^^^ (half _ (coef (mulUnreduced (el (r.getD 0 0)) (el (r.getD 2 0))) _) ^^^ half _ (coef (mulUnreduced (el (r.getD 1 0)) (el (r.getD 3 0))) _))
    ac_rfl
  · simp only [h, ite_false, coef_xor, half_xor, sumE_two, rowOf]
    show half _ (coef (mulUnreduced ((el (r.getD 0 0)).add (el (s.getD 0 0))) ((el (r.getD 2 0)).add (el (s.getD 2 0)))) _) ^^^
        (half _ (coef (mulUnreduced ((el (r.getD 1 0)).add (el (s.getD 1 0))) ((el (r.getD 3 0)).add (el (s.getD 3 0)))) _) ^^^ _) =
      _ ^^^ (half _ (coef (mulUnreduced ((el (r.getD 0 0)).add (el (s.getD 0 0))) ((el (r.getD 2 0)).add (el (s.getD 2 0)))) _) ^^^
        half _ (coef (mulUnreduced ((el (r.getD 1 0)).add (el (s.getD 1 0))) ((el (r.getD 3 0)).add (el (s.getD 3 0)))) _))
    ac_rfl

variable {D : Nat → List Term} {e : Tab} {g : Nat → BitVec 64} {rs : List (List Nat)} {gr ga : Nat → Nat}

/-- **The rows' words are in the ghosts `gr`.** -/
theorem outC_rows (hD : ∀ i, den (limbN el) (D i) = limbN el i) (he : ∀ j l, look e j = some l → g j = den (limbN el) l)
    (h : outC D e rs gr ga = true) {i : Nat} (hi : i < 12 * rs.length) : g (gr i) = rowW (rowOf el (rs.getD (i / 12) [])) (i % 12) := by
  unfold outC at h
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 i (List.mem_range.mpr hi)
  split at h
  · rename_i l hl
    rw [he _ _ hl, sameT_sound hD h]
    have e1 : i % 12 / 3 % 4 = i % 12 / 3 := by omega
    have e2 : i % 12 % 3 = i % 3 := by omega
    unfold rowW rowOf
    simp only [den, List.foldr_cons, List.foldr_nil, Atom.val, e1, e2]
    have : ∀ x : BitVec 64, opV 0 x = x := fun x ↦ by simp [opV]
    rw [this, BitVec.xor_zero]
    unfold limbN
    rw [show (3 * (rs.getD (i / 12) []).getD (i % 12 / 3) 0 + i % 3) / 3 = (rs.getD (i / 12) []).getD (i % 12 / 3) 0 by omega,
      show (3 * (rs.getD (i / 12) []).getD (i % 12 / 3) 0 + i % 3) % 3 = i % 3 by omega]
  · cases h

/-- **The sums' new words are in the ghosts `ga`.** -/
theorem outC_acc (hD : ∀ i, den (limbN el) (D i) = limbN el i) (he : ∀ j l, look e j = some l → g j = den (limbN el) l) {acc : Sums}
    (hw : ∀ i < 12, limbN el (60 + i) = accW acc i) (h : outC D e rs gr ga = true) (h2 : rs.length = 2) {i : Nat} (hi : i < 12) :
    g (ga i) = accW (pairStep acc (rowOf el (rs.getD 0 [])) (rowOf el (rs.getD 1 []))) i := by
  unfold outC at h
  have h := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).resolve_left (by simp [h2])
  have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  split at h
  · rename_i l hl
    rw [he _ _ hl, sameT_sound hD h, den_accT hw _ _ hi]
  · cases h

/-! ## The words' bytes -/

theorem rowByte_eq (r : Row) (i : Nat) : rowByte r i = byteOf (rowW r (i / 8)) (i % 8) := by
  unfold rowByte rowW f192Byte limb byteOf
  have e1 : i / 24 % 4 = i / 8 / 3 % 4 := by omega
  simp only [e1]
  have e2 : i % 24 % 8 = i % 8 := by omega
  rw [e2, Nat.pow_mul]
  by_cases h0 : i % 24 < 8
  · rw [ite_eq_left h0, ite_eq_left (by omega)]
  · rw [ite_eq_right h0]
    by_cases h1 : i % 24 < 16
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A byte of a double word is one of its half's. -/
theorem half_byte (x : BitVec 128) {i : Nat} (hi : i < 16) :
    UInt8.ofNat (x.toNat / 256 ^ i) = byteOf (half (decide (i / 8 = 1)) x) (i % 8) := by
  unfold byteOf half
  by_cases h : i < 8
  · have h0 : ¬ i / 8 = 1 := by omega
    simp only [h0, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_setWidth]
    rw [show i % 8 = i by omega, Nat.pow_mul]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    have e : (2 : Nat) ^ 64 = (2 ^ 8) ^ i * ((2 ^ 8) ^ (7 - i) * 2 ^ 8) := by rw [← Nat.pow_succ, ← Nat.pow_add, ← Nat.pow_mul]; congr 1; omega
    rw [show (256 : Nat) = 2 ^ 8 from rfl, e, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]
  · have h1 : i / 8 = 1 := by omega
    simp only [h1, decide_true, ite_true, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hx : x.toNat / 2 ^ 64 < 2 ^ 64 := by have := x.isLt; omega
    rw [Nat.mod_eq_of_lt hx, Nat.div_div_eq_div_mul]
    have e : 256 ^ i = 2 ^ 64 * 2 ^ (8 * (i % 8)) := by
      rw [← Nat.pow_add, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      congr 1
      omega
    rw [e]

theorem unredByte_eq (u : F192Unreduced) {i : Nat} (hi : i < 48) :
    unredByte u i = byteOf (half (decide (i / 8 % 2 = 1)) (coef u (i / 16))) (i % 8) := by
  have e : ∀ x : BitVec 128, UInt8.ofNat (x.toNat / 256 ^ (i % 16)) = byteOf (half (decide (i / 8 % 2 = 1)) x) (i % 8) := fun x ↦ by
    rw [half_byte x (by omega), show i % 16 / 8 = i / 8 % 2 by omega, show i % 16 % 8 = i % 8 by omega]
  unfold unredByte coef
  simp only [e]
  by_cases h0 : i < 16
  · simp only [h0, show i / 16 = 0 by omega, ite_true]
  · by_cases h1 : i < 32
    · simp only [h0, h1, show i / 16 = 1 by omega, one_ne_zero, ite_true, ite_false]
    · simp only [h0, h1, show i / 16 = 2 by omega, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false]

theorem sumsByte_eq (s : Sums) {i : Nat} (hi : i < 96) : sumsByte s i = byteOf (accW s (i / 8)) (i % 8) := by
  unfold sumsByte accW
  by_cases h : i < 48
  · rw [ite_eq_left h, ite_eq_left (by omega), unredByte_eq _ h, show i / 8 % 6 / 2 = i / 16 by omega]
  · rw [ite_eq_right h, ite_eq_right (by omega), unredByte_eq _ (by omega), show i / 8 % 6 / 2 = (i - 48) / 16 by omega,
      show (i - 48) / 8 % 2 = i / 8 % 2 by omega, show (i - 48) % 8 = i % 8 by omega]

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
