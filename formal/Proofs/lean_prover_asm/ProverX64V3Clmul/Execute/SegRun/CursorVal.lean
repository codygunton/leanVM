module

public import Mathlib.Data.BitVec

/-!
# `segments::run` and its worker (x86-64): the cursors' values

The loops that build `Prediction::start(k).cursors` (the worker's `vec1`/`one1`/`vec2`/`one2`, the
merge's `wVecA`/`wOneA`) store `cursors[i] + steps[i] (k - 2)` modulo `2 ^ 64`:

- `lane_mul`: the vector loops' product from 32-bit halves (`vpmuludq`) is the product;
- `sub2_val`: `k - 2` as `leaq -2(%k)` computes it, `2 <= k`;
- `cur_val`: the store's value as a number.
-/

namespace ProverX64V3Clmul.Execute.SegRun

public section

/-- **A 64-bit product from its 32-bit halves**, as the vector loops compute it
(`vpmuludq` of the low halves, the cross products shifted by 32). -/
theorem lane_mul (x y : BitVec 64) :
    (x &&& 4294967295#64) * (y &&& 4294967295#64) +
      (((x &&& 4294967295#64) * (y >>> 32 &&& 4294967295#64) +
        (x >>> 32 &&& 4294967295#64) * (y &&& 4294967295#64)) <<< 32) = x * y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have m : (4294967295#64).toNat = 2 ^ 32 - 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, m, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hxh : x.toNat / 2 ^ 32 % 2 ^ 32 = x.toNat / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  have hyh : y.toNat / 2 ^ 32 % 2 ^ 32 = y.toNat / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [hxh, hyh]
  have ex : x.toNat = x.toNat / 2 ^ 32 * 2 ^ 32 + x.toNat % 2 ^ 32 := (Nat.div_add_mod' _ _).symm
  have ey : y.toNat = y.toNat / 2 ^ 32 * 2 ^ 32 + y.toNat % 2 ^ 32 := (Nat.div_add_mod' _ _).symm
  generalize x.toNat / 2 ^ 32 = xh at *
  generalize x.toNat % 2 ^ 32 = xl at *
  generalize y.toNat / 2 ^ 32 = yh at *
  generalize y.toNat % 2 ^ 32 = yl at *
  rw [ex, ey]
  have e : (xh * 2 ^ 32 + xl) * (yh * 2 ^ 32 + yl) =
      (xl * yl + (xl * yh + xh * yl) * 2 ^ 32) + (xh * yh) * 2 ^ 64 := by grind
  rw [e, Nat.add_mul_mod_self_right]
  simp only [Nat.add_mod_mod, Nat.mod_add_mod]
  generalize xl * yh + xh * yl = B
  have h : B * 2 ^ 32 = B % 2 ^ 64 * 2 ^ 32 + B / 2 ^ 64 * 2 ^ 32 * 2 ^ 64 := by
    have := Nat.mod_add_div B (2 ^ 64)
    grind
  rw [h, ← Nat.add_assoc, Nat.add_mul_mod_self_right]

/-- `k - 2` as `leaq -2(%k)` computes it, for `2 ≤ k`. -/
theorem sub2_val {a : Nat} (h2 : 2 ≤ a) :
    BitVec.ofNat 64 a + 18446744073709551614#64 = BitVec.ofNat 64 (a - 2) := by
  have e : a + 18446744073709551614 = (a - 2) + 2 ^ 64 := by omega
  rw [show (18446744073709551614#64) = BitVec.ofNat 64 18446744073709551614 from rfl,
    ← BitVec.ofNat_add, e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.add_mod_right]

/-- **Iteration `k`'s cursor**: `cursors[i] + steps[i] * (k - 2)` is `start(a).cursors[i]`'s (`Worker.curAt`). -/
theorem cur_val (cur step a : Nat) :
    BitVec.ofNat 64 cur + BitVec.ofNat 64 step * BitVec.ofNat 64 (a - 2) =
      BitVec.ofNat 64 (cur + (a - 2) * step) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_add_mod,
    Nat.add_mod_mod, ← Nat.mul_mod, Nat.mul_comm step]

end

end ProverX64V3Clmul.Execute.SegRun
