module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Run
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Rows
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Dispatch
import ProverAsm.FieldE.Equiv
import ProverAsm.Model.KeccakGkr.Open.StepSums

/-!
# The elements of `slot_slices`' vectors

- `unred a j`: element `j` of a vector of bytes `a`, an `F192Unreduced`; `valE`: its value in `E`. `unredAt_vec`: what memory holds.
- `valE_xor`: the exclusive or of vectors is the sum in `E`. `val_prod`: the added products are the products in `E`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.RowsSums (unredAt unredByte unredAt_bytes)

@[expose] public section

/-- Element `j` of a vector of `F192Unreduced`s of bytes `a`. -/
def unred (a : Nat → UInt8) (j : Nat) : F192Unreduced :=
  let w := fun q ↦ wordB fun u ↦ a (48 * j + 8 * q + u)
  ⟨pair (w 0) (w 1), pair (w 2) (w 3), pair (w 4) (w 5)⟩

/-- Its value. -/
def valE (a : Nat → UInt8) (j : Nat) : E := (unred a j).reduce.toE

end

public section

/-! ## Words and their bytes -/

theorem byteOf_toNat (w : BitVec 64) (i : Nat) : (Sym.byteOf w i).toNat = w.toNat / 256 ^ i % 256 := by
  rw [Sym.byteOf, UInt8.toNat_ofNat', Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by norm_num]

/-- A number's digits to the base 256. -/
theorem digits (f : Nat → UInt8) : ∀ n, ((List.range n).map fun i ↦ (f i).toNat * 256 ^ i).sum < 256 ^ n ∧
    ∀ k < n, ((List.range n).map fun i ↦ (f i).toNat * 256 ^ i).sum / 256 ^ k % 256 = (f k).toNat
  | 0 => ⟨Nat.one_pos, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := digits f n
    have hf : (f n).toNat < 256 := (f n).toNat_lt
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    generalize ((List.range n).map fun i ↦ (f i).toNat * 256 ^ i).sum = s at h1 h2 ⊢
    refine ⟨?_, fun k hk ↦ ?_⟩
    · calc s + (f n).toNat * 256 ^ n < 256 ^ n + (f n).toNat * 256 ^ n := Nat.add_lt_add_right h1 _
        _ = ((f n).toNat + 1) * 256 ^ n := by ring
        _ ≤ 256 * 256 ^ n := Nat.mul_le_mul_right _ hf
        _ = 256 ^ (n + 1) := by ring
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · obtain ⟨r, rfl⟩ : ∃ r, n = k + 1 + r := ⟨n - (k + 1), by omega⟩
        rw [show (f (k + 1 + r)).toNat * 256 ^ (k + 1 + r) = 256 ^ k * (256 * ((f (k + 1 + r)).toNat * 256 ^ r)) by ring,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)), Nat.add_mul_mod_self_left, h2 k h]
      · rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by norm_num)), Nat.div_eq_of_lt h1, Nat.zero_add, Nat.mod_eq_of_lt hf]

theorem byteOf_wordB (f : Nat → UInt8) {i : Nat} (hi : i < 8) : Sym.byteOf (wordB f) i = f i := by
  apply UInt8.toNat_inj.1
  rw [byteOf_toNat, wordB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((digits f 8).1.trans_eq (by norm_num)), (digits f 8).2 i hi]

/-- A word is its bytes. -/
theorem word_ext {x y : BitVec 64} (h : ∀ i < 8, Sym.byteOf x i = Sym.byteOf y i) : x = y := by
  have bit : ∀ (z : BitVec 64) (b : Nat), (Sym.byteOf z (b / 8)).toNat.testBit (b % 8) = z.toNat.testBit b := fun z b ↦ by
    rw [Sym.byteOf, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
      Nat.mod_add_div]
  refine BitVec.eq_of_getLsbD_eq fun b hb ↦ ?_
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, ← bit x, ← bit y, h _ (by omega)]

theorem wordB_xor (f g : Nat → UInt8) : wordB (fun i ↦ f i ^^^ g i) = wordB f ^^^ wordB g :=
  word_ext fun i hi ↦ by rw [byteOf_xor, byteOf_wordB _ hi, byteOf_wordB _ hi, byteOf_wordB _ hi]

theorem wordB_eq {f : Nat → UInt8} {w : BitVec 64} (h : ∀ i < 8, f i = Sym.byteOf w i) : wordB f = w :=
  word_ext fun i hi ↦ by rw [byteOf_wordB _ hi, h i hi]

/-! ## The value of an element -/

theorem valE_xor (a b : Nat → UInt8) (j : Nat) : valE (fun i ↦ a i ^^^ b i) j = valE a j + valE b j := by
  unfold valE
  rw [← toE_reduce_xor]
  congr 2
  simp only [unred, F192Unreduced.xor, wordB_xor, xor_pair]

theorem valE_congr {a b : Nat → UInt8} {j j' : Nat} (h : ∀ i < 48, a (48 * j + i) = b (48 * j' + i)) : valE a j = valE b j' := by
  have w : ∀ q < 6, wordB (fun u ↦ a (48 * j + 8 * q + u)) = wordB fun u ↦ b (48 * j' + 8 * q + u) := fun q hq ↦
    word_ext fun i hi ↦ by rw [byteOf_wordB _ hi, byteOf_wordB _ hi, Nat.add_assoc, Nat.add_assoc, h _ (by omega)]
  unfold valE unred
  simp only [w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide), w 4 (by decide), w 5 (by decide)]

theorem valE_zero (j : Nat) : valE (fun _ ↦ 0) j = 0 := by
  have := valE_xor (fun _ ↦ 0) (fun _ ↦ 0) j
  simpa using this

theorem pair_toNat (lo hi : BitVec 64) : (pair lo hi).toNat = lo.toNat + hi.toNat * 2 ^ 64 := by
  rw [pair, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.or_comm, ← Nat.shiftLeft_eq, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
  exact Nat.add_comm _ _

theorem pair_byte (f g : Nat → UInt8) {i : Nat} (hi : i < 16) :
    UInt8.ofNat ((pair (wordB f) (wordB g)).toNat / 256 ^ i) = if i < 8 then f i else g (i - 8) := by
  have l := (wordB f).isLt
  rw [pair_toNat]
  by_cases h : i < 8
  · rw [ite_eq_left h, ← byteOf_wordB f h]
    apply UInt8.toNat_inj.1
    obtain ⟨r, hr⟩ : ∃ r, 8 = i + 1 + r := ⟨8 - (i + 1), by omega⟩
    have e : (2 : Nat) ^ 64 = 256 ^ i * (256 * 256 ^ r) := by
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num, hr]; ring
    rw [byteOf_toNat, UInt8.toNat_ofNat', e, show (wordB g).toNat * (256 ^ i * (256 * 256 ^ r)) = 256 ^ i * (256 * (256 ^ r * (wordB g).toNat)) by ring,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)), show (2 : Nat) ^ 8 = 256 by norm_num, Nat.add_mul_mod_self_left]
  · obtain ⟨u, rfl⟩ : ∃ u, i = 8 + u := ⟨i - 8, by omega⟩
    have hu : u < 8 := by omega
    rw [ite_eq_right h, Nat.add_sub_cancel_left, ← byteOf_wordB g hu]
    apply UInt8.toNat_inj.1
    rw [byteOf_toNat, UInt8.toNat_ofNat', Nat.pow_add, ← Nat.div_div_eq_div_mul, show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num,
      Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt l, Nat.zero_add, show (2 : Nat) ^ 8 = 256 by norm_num]

/-- **What memory holds** at a vector's element. -/
theorem unredAt_vec {sl p : BitVec 64} {n : Nat} {d : DataMem} {a : Nat → UInt8} (h : SlotVec sl n d p a) {j : Nat} (hj : j < 64 * n) :
    unredAt d (p + BitVec.ofNat 64 (48 * j)) = unred a j := unredAt_bytes fun i hi ↦ by
  rw [add_off, h.bytes _ (by omega)]
  refine congrArg some ?_
  unfold unredByte unred
  dsimp only
  have hm : i % 16 < 16 := Nat.mod_lt _ (by decide)
  rcases (show i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ 32 ≤ i by omega) with h1 | h1 | h1
  · rw [ite_eq_left h1, pair_byte _ _ hm]
    split <;> exact congrArg a (by omega)
  · rw [ite_eq_right (by omega), ite_eq_left h1.2, pair_byte _ _ hm]
    split <;> exact congrArg a (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), pair_byte _ _ hm]
    split <;> exact congrArg a (by omega)

/-! ## The product -/

theorem pair_halves (x : BitVec 128) : pair (x.setWidth 64) ((x >>> 64).setWidth 64) = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [pair_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (a := _ / _) (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact this))]
  exact Nat.mod_add_div' _ _

/-- The products' words are the unreduced product. -/
theorem prodW_eq (a b : Nat → BitVec 64) : (⟨pair (prodW a b 0) (prodW a b 1), pair (prodW a b 2) (prodW a b 3), pair (prodW a b 4) (prodW a b 5)⟩ : F192Unreduced) =
    mulUnreduced ⟨a 0, a 1, a 2⟩ ⟨b 0, b 1, b 2⟩ := by
  have lo : ∀ x y : BitVec 64, BinOp.apply .clmul .W64 x y = (BitVec.clmul x y).setWidth 64 := fun x y ↦ by simp only [BinOp.apply, ext_W64]
  have hi : ∀ x y : BitVec 64, BinOp.apply .clmulhi .W64 x y = (BitVec.clmul x y >>> 64).setWidth 64 := fun x y ↦ by simp only [BinOp.apply, ext_W64]
  have hp : ∀ x y : BitVec 64, pair ((BitVec.clmul x y).setWidth 64) ((BitVec.clmul x y >>> 64).setWidth 64) = BitVec.clmul x y := fun x y ↦ pair_halves _
  rw [mulUnreduced_eq]
  simp only [prodW, mulT, limbs, Nat.reduceDiv, Nat.reduceMod, List.foldr_cons, List.foldr_nil, ite_true, one_ne_zero, ite_false, lo, hi,
    ← xor_pair, hp, F192Unreduced.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ac_rfl

/-- The element that 24 bytes hold. -/
theorem limbW_toE {f : Nat → UInt8} {c : Nat} {y : E} (h : ∀ i < 24, f (24 * c + i) = ProverAsm.Mle.byteOf y i) :
    (⟨limbW f c 0, limbW f c 1, limbW f c 2⟩ : F192).toE = y := by
  have w : ∀ q < 3, limbW f c q = (ProverAsm.Mle.limbOf y q).lane.toBitVec := fun q hq ↦ wordB_eq fun i hi ↦ by
    rw [Nat.add_assoc, h _ (by omega)]
    apply UInt8.toNat_inj.1
    rw [byteOf_toNat, ProverAsm.Mle.byteOf, show (8 * q + i) / 8 = q by omega, show (8 * q + i) % 8 = i by omega]
    refine (ProverAsm.Model.KeccakGkr.toNat_byte _ hi).trans ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl, UInt64.toNat_toBitVec]
  rw [w 0 (by decide), w 1 (by decide), w 2 (by decide)]
  exact E.ext_c rfl rfl rfl

/-- **The added products are the products in `E`**. -/
theorem val_prod {hb sums : Nat → UInt8} {c z : Nat} {y s : E} (hy : ∀ i < 24, hb (24 * c + i) = ProverAsm.Mle.byteOf y i)
    (hs : ∀ i < 24, sums (24 * z + i) = ProverAsm.Mle.byteOf s i) : valE (prodB hb c sums) z = y * s := by
  have w : ∀ q < 6, wordB (fun u ↦ prodB hb c sums (48 * z + 8 * q + u)) = prodW (limbW hb c) (limbW sums z) q := fun q hq ↦ wordB_eq fun i hi ↦ by
    unfold prodB
    rw [show (48 * z + 8 * q + i) / 48 = z by omega, show (48 * z + 8 * q + i) % 48 / 8 = q by omega, show (48 * z + 8 * q + i) % 8 = i by omega]
  unfold valE unred
  simp only [w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide), w 4 (by decide), w 5 (by decide)]
  rw [prodW_eq]
  refine (toE_mul _ _).trans ?_
  rw [limbW_toE hy, limbW_toE hs]

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
