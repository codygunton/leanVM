module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Words
import Mathlib.Tactic.LinearCombination

/-!
# One entry of the x86 `mul_split`

`power::x86::mul_split` runs `add_split` and `reduce4` on vectors, an entry to each word of a
register. On one entry it is `mulSplitLane`, on `BitVec 64` words: the sums by word offset `P m` of
the products of word `k` of `a` and split constant `k`'s word `m`, carried into four words
(`carry`), then reduced: the quotient word `q` from the top word and Barrett's constant's third
word, and `q` times the modulus carried into three words added. `mulSplitLane_toNat`: its words are
`PowerField.mulSplit`'s, on the words' numbers, for any field whose constants the words are.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open Polynomial ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open BinaryField
open ProverAsm.Field (toPoly_clmul)
open ProverAsm.Model.KeccakGkr.Layer (mulWide)

@[expose] public section

/-- `add_split`'s sum at word offset `m`: `Σ_k a_k · sp_k[m]`, 128 bits. -/
def splitSum (a : ℕ → BitVec 64) (sp : ℕ → ℕ → BitVec 64) (m : ℕ) : BitVec 128 :=
  BitVec.clmul (a 0) (sp 0 m) ^^^ BitVec.clmul (a 1) (sp 1 m) ^^^ BitVec.clmul (a 2) (sp 2 m)

/-- `reduce4`'s quotient word of the top word `h`. -/
def quotLane (b2 h : BitVec 64) : BitVec 64 := h ^^^ hi (BitVec.clmul h b2)

/-- `reduce4` of four words `p`, at Barrett's third word `b2` and the modulus' words `md`. -/
def reduceLane (b2 : BitVec 64) (md : ℕ → BitVec 64) (p : ℕ → BitVec 64) (k : ℕ) : BitVec 64 :=
  carry 3 (fun j ↦ BitVec.clmul (quotLane b2 (p 3)) (md j)) k ^^^ p k

/-- **One entry of `mul_split`**: `a` times the element whose split constants are `sp`. -/
def mulSplitLane (b2 : BitVec 64) (md : ℕ → BitVec 64) (a : ℕ → BitVec 64)
    (sp : ℕ → ℕ → BitVec 64) : ℕ → BitVec 64 :=
  reduceLane b2 md (carry 3 (splitSum a sp))

/-- The high word's number. -/
theorem toNat_hi (p : BitVec 128) : (hi p).toNat = p.toNat >>> 64 := by
  rw [hi, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt]
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by have := p.isLt; omega)

/-- A product's number is `mulWide`'s. -/
theorem toNat_clmul64 (a b : BitVec 64) : (BitVec.clmul a b).toNat = mulWide a.toNat b.toNat :=
  toNat_clmul a b

/-- `wordsAt` of `addMul 1 3` from zero words: the word times the three. -/
private theorem wordsAt_addMul13 {a : ℕ} (ha : a < 2 ^ 64) {b : ℕ → ℕ} (hb : Words 3 b)
    {acc : ℕ → ℕ} :
    wordsAt 4 (addMul 1 3 (fun _ ↦ a) b acc) x = wordsAt 4 acc x + bitsAt 64 a x * wordsAt 3 b x := by
  rw [wordsAt_addMul (by norm_num) (fun _ _ ↦ ha) hb, wordsAt_one]

/-- The carried products' polynomial: `Σ_j X^(64 j)·P_j`. -/
private theorem wordsPoly_carry3 (P : ℕ → BitVec 128) :
    wordsPoly 4 (carry 3 P) = ∑ j ∈ Finset.range 3, X ^ (64 * j) * toPoly (P j) :=
  wordsPoly_carry 3 P

/-- `addSplit`'s four words from zero. -/
private theorem addSplit_eq (a : ℕ → ℕ) (sp : ℕ → ℕ → ℕ) :
    PowerField.addSplit (fun _ ↦ 0) a sp =
      addMul 1 3 (fun _ ↦ a 2) (sp 2) (addMul 1 3 (fun _ ↦ a 1) (sp 1)
        (addMul 1 3 (fun _ ↦ a 0) (sp 0) fun _ ↦ 0)) := by
  unfold PowerField.addSplit
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_nil]

/-- **`add_split`'s words**: the carried sums by offset are `addSplit`'s four words. -/
theorem carry_splitSum (a : ℕ → BitVec 64) (sp : ℕ → ℕ → BitVec 64) :
    Words 4 (PowerField.addSplit (fun _ ↦ 0) (fun k ↦ (a k).toNat) fun k j ↦ (sp k j).toNat) ∧
    ∀ k < 4, (carry 3 (splitSum a sp) k).toNat =
      PowerField.addSplit (fun _ ↦ 0) (fun k ↦ (a k).toNat) (fun k j ↦ (sp k j).toNat) k := by
  have hsp : ∀ k, Words 3 fun j ↦ (sp k j).toNat := fun k ↦ words_toNat 3 (sp k)
  have hw : Words 4 (PowerField.addSplit (fun _ ↦ 0) (fun k ↦ (a k).toNat) fun k j ↦ (sp k j).toNat) := by
    rw [addSplit_eq]
    exact words_addMul (fun _ _ ↦ (a 2).isLt) (hsp 2) (words_addMul (fun _ _ ↦ (a 1).isLt) (hsp 1)
      (words_addMul (fun _ _ ↦ (a 0).isLt) (hsp 0) (fun _ _ ↦ Nat.two_pow_pos _)))
  refine ⟨hw, wordsAt_X_inj (words_toNat 4 _) hw ?_⟩
  rw [← wordsPoly_eq_wordsAt, wordsPoly_carry3, addSplit_eq, wordsAt_addMul13 (a 2).isLt (hsp 2),
    wordsAt_addMul13 (a 1).isLt (hsp 1), wordsAt_addMul13 (a 0).isLt (hsp 0), wordsAt_zero_words]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, splitSum, toPoly_xor', toPoly_clmul,
    ← wordsPoly_eq_wordsAt, toPoly_eq_bitsAt, wordsPoly]
  ring

/-- **`reduce4`'s words**: `reduceLane` of words whose numbers are `p` is `PowerField.reduce4` of
`p`, at a field whose constants are the words. -/
theorem reduceLane_toNat (F : PowerField) {b2 : BitVec 64} {md : ℕ → BitVec 64}
    (hb : F.barrett 2 = b2.toNat) (hm : ∀ k < 3, F.modulus k = (md k).toNat) (p : ℕ → BitVec 64)
    {k : ℕ} (hk : k < 3) :
    (reduceLane b2 md p k).toNat = F.reduce4 (fun j ↦ (p j).toNat) k := by
  have hq : (quotLane b2 (p 3)).toNat = F.quot (p 3).toNat := by
    rw [quotLane, BitVec.toNat_xor, toNat_hi, toNat_clmul64, PowerField.quot, hb]
  have hmw : Words 3 F.modulus := fun k hk ↦ by rw [hm k hk]; exact (md k).isLt
  have hrw : Words 4 (F.rem (p 3).toNat) :=
    words_addMul (fun _ _ ↦ by rw [← hq]; exact BitVec.isLt _) hmw (fun _ _ ↦ Nat.two_pow_pos _)
  have hrem : ∀ j < 4, (carry 3 (fun j ↦ BitVec.clmul (quotLane b2 (p 3)) (md j)) j).toNat =
      F.rem (p 3).toNat j := by
    refine wordsAt_X_inj (words_toNat 4 _) hrw ?_
    rw [← wordsPoly_eq_wordsAt, wordsPoly_carry3, PowerField.rem, ← hq,
      wordsAt_addMul13 (BitVec.isLt _) hmw, wordsAt_zero_words, zero_add,
      wordsAt_congr (w := fun k ↦ (md k).toNat) hm, ← wordsPoly_eq_wordsAt]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, toPoly_clmul, wordsPoly,
      toPoly_eq_bitsAt]
    ring
  rw [reduceLane, BitVec.toNat_xor, hrem k (by omega), Nat.xor_comm]
  simp only [PowerField.reduce4, hk, ite_true]

/-- **One entry of `mul_split` is `PowerField.mulSplit`**, on the words' numbers. -/
theorem mulSplitLane_toNat (F : PowerField) {b2 : BitVec 64} {md : ℕ → BitVec 64}
    (hb : F.barrett 2 = b2.toNat) (hm : ∀ k < 3, F.modulus k = (md k).toNat)
    (a : ℕ → BitVec 64) (sp : ℕ → ℕ → BitVec 64) {k : ℕ} (hk : k < 3) :
    (mulSplitLane b2 md a sp k).toNat =
      F.mulSplit (fun k ↦ (a k).toNat) (fun k j ↦ (sp k j).toNat) k := by
  rw [mulSplitLane, reduceLane_toNat F hb hm _ hk, PowerField.mulSplit]
  simp only [PowerField.reduce4, hk, ite_true, (carry_splitSum a sp).2 k (by omega),
    (carry_splitSum a sp).2 3 (by omega)]

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
