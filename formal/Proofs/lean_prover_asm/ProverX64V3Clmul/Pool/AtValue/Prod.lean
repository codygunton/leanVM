module

public import ProverAsm.Runtime.Sites.AtValueSite
public import ProverAsm.FieldE.Equiv
public import Elf.X64.Sym

/-!
# An unreduced product's lanes (x86-64)

`lanes_mulUnreduced`: the six 64-bit lanes of `x86_64::mul_unreduced(a, b)` as the slot holds them
(`u384`), each the `xor` of the low (`lo`) or high (`hi`) words of three or four carry-less
products of the factors' coefficients, the words the executor's `clmul` and `clmulhi` give.
-/

namespace ProverX64V3Clmul.Pool.AtValue

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE ProverAsm.Runtime

@[expose] public section

/-- The low word of a carry-less product (the executor's `clmul`). -/
def lo (x y : BitVec 64) : BitVec 64 := (BitVec.clmul x y).setWidth 64

/-- The high word of a carry-less product (the executor's `clmulhi`). -/
def hi (x y : BitVec 64) : BitVec 64 := (BitVec.clmul x y >>> 64).setWidth 64

end

public section

theorem lane_u384 (u : F192Unreduced) :
    lane64 (u384 u) 0 = u.d0.extractLsb' 0 64 ∧ lane64 (u384 u) 1 = u.d0.extractLsb' 64 64 ∧
    lane64 (u384 u) 2 = u.d1.extractLsb' 0 64 ∧ lane64 (u384 u) 3 = u.d1.extractLsb' 64 64 ∧
    lane64 (u384 u) 4 = u.d2.extractLsb' 0 64 ∧ lane64 (u384 u) 5 = u.d2.extractLsb' 64 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [lane64, u384, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), show 128 + i - 128 = i by omega,
      Nat.zero_add]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), show 192 + i - 128 = 64 + i by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show 256 + i - 128 - 128 = i by omega,
      Nat.zero_add]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show 320 + i - 128 - 128 = 64 + i by omega]

theorem lo_eq (x y : BitVec 64) : lo x y = (BitVec.clmul x y).extractLsb' 0 64 := by
  ext i h; simp [lo, BitVec.getElem_extractLsb', BitVec.getElem_setWidth]

theorem hi_eq (x y : BitVec 64) : hi x y = (BitVec.clmul x y).extractLsb' 64 64 := by
  ext i h; simp [AtValue.hi, BitVec.getElem_extractLsb', BitVec.getElem_setWidth]

/-- **The six lanes of an unreduced product.** -/
theorem lanes_mulUnreduced (a b : F192) :
    lane64 (u384 (mulUnreduced a b)) 0 =
      lo a.c0 b.c0 ^^^ lo (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^ lo a.c1 b.c1 ^^^ lo a.c2 b.c2 ∧
    lane64 (u384 (mulUnreduced a b)) 1 =
      hi a.c0 b.c0 ^^^ hi (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^ hi a.c1 b.c1 ^^^ hi a.c2 b.c2 ∧
    lane64 (u384 (mulUnreduced a b)) 2 =
      lo a.c0 b.c0 ^^^ lo (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^ lo (a.c0 ^^^ a.c1) (b.c0 ^^^ b.c1) ∧
    lane64 (u384 (mulUnreduced a b)) 3 =
      hi a.c0 b.c0 ^^^ hi (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^ hi (a.c0 ^^^ a.c1) (b.c0 ^^^ b.c1) ∧
    lane64 (u384 (mulUnreduced a b)) 4 =
      lo a.c0 b.c0 ^^^ lo a.c1 b.c1 ^^^ lo (a.c0 ^^^ a.c2) (b.c0 ^^^ b.c2) ∧
    lane64 (u384 (mulUnreduced a b)) 5 =
      hi a.c0 b.c0 ^^^ hi a.c1 b.c1 ^^^ hi (a.c0 ^^^ a.c2) (b.c0 ^^^ b.c2) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := lane_u384 (mulUnreduced a b)
  rw [h0, h1, h2, h3, h4, h5, mulUnreduced_eq]
  simp only [BitVec.extractLsb'_xor, lo_eq, hi_eq, and_self]

/-- Lane `j` of an `xor`. -/
theorem lane64_xor {n : Nat} (x y : BitVec n) (j : Nat) :
    lane64 (x ^^^ y) j = lane64 x j ^^^ lane64 y j := by
  simp only [lane64, BitVec.extractLsb'_xor]

end

end ProverX64V3Clmul.Pool.AtValue
