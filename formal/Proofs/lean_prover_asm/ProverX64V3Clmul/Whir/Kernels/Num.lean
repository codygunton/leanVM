module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Elf.X64.Sym.ReplaceLow

/-!
# Numbers in words

The code's offsets and counts as numbers: `ofNat` of a sum, a product, a shift, a difference, a quotient, a remainder; and the symbolic forms that compute
them (`add`, `mul`, `shl`, `x3`).
-/

namespace ProverX64V3Clmul.Whir.Kernels

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Whir.ChunkWalk

@[expose] public section

def add (a b : Sym) : Sym := .bin .add .W64 a b
def mul (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)
def shl (a : Sym) (n : Nat) : Sym := .bin .shl .W64 a (.lit n)
/-- `3 a`, by `lea`. -/
def x3 (a : Sym) : Sym := add a (mul a 2)

end

public section

theorem nadd (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := (BitVec.ofNat_add a b).symm
theorem nmul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := (BitVec.ofNat_mul a b).symm
theorem nshl (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
theorem nsub {a b : Nat} (h : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  rw [BitVec.sub_eq_iff_eq_add, nadd, Nat.sub_add_cancel h]
theorem nshr {a : Nat} (k : Nat) (h : a < 2 ^ 64) : BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  have := Nat.div_le_self a (2 ^ k)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_of h, toNat_ofNat_of (by omega), Nat.shiftRight_eq_div_pow]
theorem nand {a : Nat} (k : Nat) (hk : k < 64) (h : a < 2 ^ 64) : BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (a % 2 ^ k) := by
  have h2 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have := Nat.mod_le a (2 ^ k)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_of h, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), Nat.and_two_pow_sub_one_eq_mod]

/-- **The low bits by `bzhi`**, of a number that has no others: the count is the low byte of its register. -/
theorem nbzhi {a b : Nat} (v : BitVec 64) (ha : a < 2 ^ b) (hb : b < 64) :
    BinOp.apply .bzhi .W64 (BitVec.ofNat 64 a) (BinOp.apply .merge .W8 v (BitVec.ofNat 64 b)) = BitVec.ofNat 64 a := by
  have h2 : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
  have hm : (low .W8 (BinOp.apply .merge .W8 v (BitVec.ofNat 64 b))).toNat = b := by
    have e : low .W8 (BinOp.apply .merge .W8 v (BitVec.ofNat 64 b)) = BitVec.setWidth 8 (BitVec.ofNat 64 b) :=
      setWidth_replaceLow v (BitVec.setWidth 8 (BitVec.ofNat 64 b))
    rw [e, BitVec.toNat_setWidth, toNat_ofNat_of (by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))
  simp only [BinOp.apply, low_W64, ext_W64] at hm ⊢
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  simp only [Width.bits, BitVec.toNat_setWidth, toNat_ofNat_of (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt ha]
  omega

/-- The last three bits. -/
theorem and7 {a : Nat} (h : a < 2 ^ 64) : BitVec.ofNat 64 a &&& BitVec.ofNat 64 7 = BitVec.ofNat 64 (a % 8) := nand 3 (by decide) h

section
variable [Kraken.Labels] {env : Env} {s : Sym} {v k : Nat}

theorem mul_eval (h : s.eval env = BitVec.ofNat 64 v) : (mul s k).eval env = BitVec.ofNat 64 (v * k) := by
  show BinOp.apply .mul .W64 (s.eval env) (BitVec.ofNat 64 k) = _
  rw [h, mul64, nmul]

theorem x3_eval (h : s.eval env = BitVec.ofNat 64 v) : (x3 s).eval env = BitVec.ofNat 64 (3 * v) := by
  show BinOp.apply .add .W64 (s.eval env) ((mul s 2).eval env) = _
  rw [mul_eval h, h, add64, nadd]; congr 1; omega

theorem shl_eval (hk : k < 64) (h : s.eval env = BitVec.ofNat 64 v) : (shl s k).eval env = BitVec.ofNat 64 (v * 2 ^ k) := by
  show BinOp.apply .shl .W64 (s.eval env) (BitVec.ofNat 64 k) = _
  rw [h, shl64 _ hk, nshl]

end

end

end ProverX64V3Clmul.Whir.Kernels
