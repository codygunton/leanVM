module

public import ProverAsm.Model.KeccakGkr.Power.Model
public import ProverAsm.Model.KeccakGkr.Clmul.Vector
import Mathlib.Tactic.LinearCombination

/-!
# Words as binary polynomials, both ways

`power.rs`'s model (`Power`) holds words as numbers and reads them at a point (`wordsAt`); the
vector model (`Clmul`) holds them as `BitVec 64` and reads them as binary polynomials
(`wordsPoly`). At `X` of `(ZMod 2)[X]` the two agree (`wordsAt_X`), and a run of words is
determined by its polynomial (`wordsAt_X_inj`): a word of the kernels' results equals a word of the
portable model's once their polynomials do.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open Polynomial ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open BinaryField
open ProverAsm.Field (toPoly_clmul eq_of_toPoly_eq)

@[expose] public section

/-- `X` in `(ZMod 2)[X]`, where `Power`'s words are read. -/
noncomputable abbrev x : (ZMod 2)[X] := X

/-- A word's polynomial is its bits at `X`. -/
theorem toPoly_eq_bitsAt (v : BitVec 64) : toPoly v = bitsAt 64 v.toNat x := by
  ext t
  rw [coeff_toPoly, bitsAt_eq_sum, finsetSum_coeff]
  simp only [apply_ite (fun p : (ZMod 2)[X] ↦ p.coeff t), coeff_X_pow, coeff_zero,
    BitVec.testBit_toNat]
  by_cases ht : t < 64
  · rw [Finset.sum_eq_single t (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦
      absurd (Finset.mem_range.2 ht) h)]
    simp
  · rw [BitVec.getLsbD_of_ge v t (by omega), Finset.sum_eq_zero fun b hb ↦ by
      have : b ≠ t := by have := Finset.mem_range.1 hb; omega
      simp [Ne.symm this]]
    simp

/-- The words of `f` as `BitVec 64`s. -/
def bv (f : ℕ → ℕ) : ℕ → BitVec 64 := fun k ↦ BitVec.ofNat 64 (f k)

/-- **`Power`'s words at `X` are `Clmul`'s polynomial** of the same words. -/
theorem wordsAt_X {n : ℕ} {f : ℕ → ℕ} (hf : Words n f) : wordsAt n f x = wordsPoly n (bv f) := by
  rw [wordsAt, wordsPoly]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [bv, toPoly_eq_bitsAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hf k (Finset.mem_range.1 hk))]

/-- **A run of words is determined by its value at `X`.** -/
theorem wordsAt_X_inj {n : ℕ} {f g : ℕ → ℕ} (hf : Words n f) (hg : Words n g)
    (h : wordsAt n f x = wordsAt n g x) : ∀ k < n, f k = g k := by
  intro k hk
  have := wordsPoly_inj (f := bv f) (g := bv g) (by rw [← wordsAt_X hf, ← wordsAt_X hg]; exact h) k hk
  simp only [bv] at this
  have := congrArg BitVec.toNat this
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hf k hk),
    Nat.mod_eq_of_lt (hg k hk)] at this

/-- The numbers of `BitVec 64` words are words. -/
theorem words_toNat (n : ℕ) (f : ℕ → BitVec 64) : Words n fun k ↦ (f k).toNat :=
  fun k _ ↦ (f k).isLt

/-- **`Clmul`'s polynomial of words is `Power`'s value of their numbers.** -/
theorem wordsPoly_eq_wordsAt (n : ℕ) (f : ℕ → BitVec 64) :
    wordsPoly n f = wordsAt n (fun k ↦ (f k).toNat) x := by
  rw [wordsAt_X (words_toNat n f)]
  exact wordsPoly_congr fun k _ ↦ by simp [bv]

/-- In characteristic two, `2 = 0`. -/
theorem two_eq_zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
