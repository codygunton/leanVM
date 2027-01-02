module

public import ProverAsm.Bus.X64.Sort.IpnU.Elem
public import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.Ring

/-!
# `ipnsort<usize>`: the code's arithmetic

The words the reverse's code computes: `n / 2`, the blocks' end `8 ⌊n / 16⌋` (`and_mask`), negations and shifts.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section


/-! ## The code's arithmetic -/

/-- A mask of all bits from `3` to `k`: the multiple of `8` below `a`. -/
theorem and_mask (a k : Nat) (h : a < 2 ^ k) (hk : 3 ≤ k) : a &&& (2 ^ k - 8) = 8 * (a / 8) := by
  have e1 : 8 * (a / 8) = (a >>> 3) <<< 3 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have e2 : (2 ^ k - 8 : Nat) = (2 ^ (k - 3) - 1) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : 3 ≤ i
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h2 : i - 3 < k - 3
    · simp [h2, show 3 + (i - 3) = i by omega]
    · have : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, show 3 + (i - 3) = i by omega, this]
  · simp [hi]

section
variable [Kraken.Labels] {E : Env}

theorem ev_mul (a b : Sym) : (Sym.bin .mul .W64 a b).eval E = a.eval E * b.eval E := by
  show BinOp.apply .mul .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval E = a.eval E - b.eval E := by
  show BinOp.apply .sub .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_and (a b : Sym) : (Sym.bin .and .W64 a b).eval E = a.eval E &&& b.eval E := by
  show BinOp.apply .and .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_neg (a : Sym) : (Sym.un .neg .W64 a).eval E = -a.eval E := by
  show UnOp.apply .neg .W64 (a.eval E) = _
  simp only [UnOp.apply, low_W64, ext_W64]

theorem ev_shr (a : Sym) (c : Nat) (hc : shiftCount .W64 (BitVec.ofNat 64 c) = c) :
    (Sym.bin .shr .W64 a (.lit c)).eval E = a.eval E >>> c := by
  show BinOp.apply .shr .W64 (a.eval E) (BitVec.ofNat 64 c) = _
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.ushiftRight_eq]

theorem ev_shl (a : Sym) (c : Nat) (hc : shiftCount .W64 (BitVec.ofNat 64 c) = c) :
    (Sym.bin .shl .W64 a (.lit c)).eval E = a.eval E <<< c := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 c) = _
  simp only [BinOp.apply, low_W64, ext_W64, hc]

/-- `v + 8n`. -/
theorem ev_endS {v : BitVec 64} {n : Nat} (h5 : E.vars 5 = v) (h4 : E.vars 4 = BitVec.ofNat 64 n) :
    endS.eval E = v + BitVec.ofNat 64 n * BitVec.ofNat 64 8 := by
  show (Sym.bin .add .W64 (.var 5) (.bin .mul .W64 (.var 4) (.lit 8))).eval E = _
  rw [ev_add, ev_mul, ev_var, ev_var, ev_lit, h5, h4]

end

/-- A difference of naturals, as words. -/
theorem ofNat_sub64 {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 (a - b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
  rw [eq_sub_iff_add_eq, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

/-! The code's constants as numerals, for `ring`. -/

theorem m8 : BitVec.ofNat 64 18446744073709551608 = -8 := rfl
theorem m32 : BitVec.ofNat 64 18446744073709551584 = -32 := rfl
theorem m64 : BitVec.ofNat 64 18446744073709551552 = -64 := rfl
theorem c0 : BitVec.ofNat 64 0 = 0 := rfl
theorem c1 : BitVec.ofNat 64 1 = 1 := rfl
theorem c8 : BitVec.ofNat 64 8 = 8 := rfl
theorem c32 : BitVec.ofNat 64 32 = 32 := rfl
theorem c64 : BitVec.ofNat 64 64 = 64 := rfl

/-- Linear arithmetic on 64-bit words: the naturals' sums, differences (their order by `omega`) and products split,
the constants numerals, then `ring`. -/
macro "bv_ring" : tactic => `(tactic| (simp (disch := omega) only [ofNat_sub64, BitVec.ofNat_add, BitVec.ofNat_mul,
  m8, m32, m64, c0, c1, c8, c32, c64]; ring))

/-- `-x = -c - y` as values. -/
theorem neg_eq_neg_sub {x y c : Nat} (hx : x < 2 ^ 64) (hy : y + c < 2 ^ 64) :
    -BitVec.ofNat 64 x = -BitVec.ofNat 64 c + -BitVec.ofNat 64 y ↔ x = y + c := by
  constructor
  · intro h
    have h' : BitVec.ofNat 64 x = BitVec.ofNat 64 (y + c) := by
      rw [BitVec.ofNat_add, ← neg_neg (BitVec.ofNat 64 x), h]; ring
    exact (ofNat_inj hx hy).mp h'
  · rintro rfl
    rw [BitVec.ofNat_add]; ring

end

end ProverAsm.Bus.X64.Sort.IpnU
