module

public import ProverAsm.Commit.X64.RunLayers.Loop
public import ProverAsm.Bus.X64.Products.Chunks.Arith
import ProverAsm.Heavy

/-!
# The assertions of `run_layers`' closures: excluded by the sizes

Each closure checks its slices' bounds, its numbers and `chunks_exact`'s counters, and goes to a panic block when a
check fails. These lemmas exclude the checks' conditions, as the walks write them, from the numbers that the words hold.

- `add_val`, `sub_val`, `mul_val`: the words' values.
- `dead_*`: a condition that the numbers exclude.
- `downs`: a word less a slab, `k` times, as `chunks_exact` walks the block's slabs; `dead_down`, `dead_last`: its
checks.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym

set_option Elab.async false

@[expose] public section

/-- `x` less `k` times `s`. -/
def downs (x s : BitVec 64) : Nat → BitVec 64
  | 0 => x
  | k + 1 => BinOp.apply .sub .W64 (downs x s k) s

end

public section

variable {x y s : BitVec 64} {m n q : Nat}

theorem word_val (hx : x = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) : x.toNat = m := by
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

theorem add_val (hx : x = BitVec.ofNat 64 m) (hy : y = BitVec.ofNat 64 n) :
    BinOp.apply .add .W64 x y = BitVec.ofNat 64 (m + n) := by
  rw [add64, hx, hy, ← BitVec.ofNat_add]

theorem mul_val (hx : x = BitVec.ofNat 64 m) (hy : y = BitVec.ofNat 64 n) :
    BinOp.apply .mul .W64 x y = BitVec.ofNat 64 (m * n) := by
  rw [mul64, hx, hy, ← BitVec.ofNat_mul]

theorem sub_val (hx : x = BitVec.ofNat 64 m) (hy : y = BitVec.ofNat 64 n) (h : n ≤ m) (hm : m < 2 ^ 64) :
    BinOp.apply .sub .W64 x y = BitVec.ofNat 64 (m - n) := by
  have h1 := word_val hx hm
  have h2 := word_val hy (Nat.lt_of_le_of_lt h hm)
  rw [sub64]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_sub, h1, h2, BitVec.toNat_ofNat]
  omega

/-- `x < y`, where `y` is at most `x`. -/
theorem dead_ult (hx : x = BitVec.ofNat 64 m) (hy : y = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (h : n ≤ m)
    (hc : CmpOp.apply .ult .W64 x y = true) : False := by
  rw [ult64, word_val hx hm, word_val hy (Nat.lt_of_le_of_lt h hm)] at hc
  exact Nat.not_lt_of_le h (of_decide_eq_true hc)

/-- Not `x < y`, where `x` is below `y`. -/
theorem dead_nult (hx : x = BitVec.ofNat 64 m) (hy : y = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (h : m < n)
    (hc : (!CmpOp.apply .ult .W64 x y) = true) : False := by
  rw [ult64, word_val hx (Nat.lt_trans h hn), word_val hy hn, decide_eq_true h] at hc
  exact Bool.noConfusion hc

/-- `x = y`, where the numbers differ. -/
theorem dead_eq (hx : x = BitVec.ofNat 64 m) (hy : y = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : m ≠ n) (hc : CmpOp.apply .eq .W64 x y = true) : False := by
  rw [eq64] at hc
  have e := congrArg BitVec.toNat (beq_iff_eq.mp hc)
  rw [word_val hx hm, word_val hy hn] at e
  exact h e

/-- `x > y`, where `x` is at most `y`. -/
theorem dead_ugt (hx : x = BitVec.ofNat 64 m) (hy : y = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (h : m ≤ n)
    (hc : (!CmpOp.apply .ult .W64 x y && !CmpOp.apply .eq .W64 x y) = true) : False := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact dead_nult hx hy hn h h1
  · rw [eq64, hx, hy, beq_self_eq_true] at h2
    exact Bool.noConfusion h2

/-- `x < 1` or `x = 1`, where `x` is above 1. -/
theorem dead_ule_one (hx : x = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) (h : 1 < m)
    (hc : (CmpOp.apply .ult .W64 x (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 x (BitVec.ofNat 64 1)) = true) :
    False := by
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · exact dead_ult hx rfl hm (Nat.le_of_lt h) hc
  · exact dead_eq hx rfl hm (by decide) (Nat.ne_of_gt h) hc

/-- `x = 0`, as a test of `x` with itself, where `x` is not 0. -/
theorem dead_zero (hx : x = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) (h : 0 < m)
    (hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = true) : False := by
  rw [and64, BitVec.and_self] at hc
  exact dead_eq hx rfl hm (by decide) (Nat.ne_of_gt h) hc

/-- The same test, negated. -/
theorem dead_not_zero (hx : x = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) (h : 0 < m)
    (hc : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0)) = false) : False :=
  dead_zero hx hm h (Bool.not_eq_eq_eq_not.mp hc)

/-- The carry of `x + y`, where the sum fits. -/
theorem dead_addC (hx : x = BitVec.ofNat 64 m) (hy : y = BitVec.ofNat 64 n) (h : m + n < 2 ^ 64)
    (hc : CmpOp.apply .addC .W64 x y = true) : False := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.unsigned, bne_iff_ne, ne_eq] at hc
  refine hc ?_
  rw [BitVec.toNat_add, word_val hx (by omega), word_val hy (by omega), Nat.mod_eq_of_lt h]
  rfl

theorem downs_eq (hx : x = BitVec.ofNat 64 (q * n)) (hs : s = BitVec.ofNat 64 n) (hlt : q * n < 2 ^ 64) :
    ∀ k ≤ q, downs x s k = BitVec.ofNat 64 ((q - k) * n)
  | 0, _ => hx
  | k + 1, hk => by
    have hle : (q - k) * n ≤ q * n := Nat.mul_le_mul_right n (Nat.sub_le q k)
    have e : (q - k) * n = (q - (k + 1)) * n + n := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    show BinOp.apply .sub .W64 (downs x s k) s = _
    rw [sub_val (downs_eq hx hs hlt k (by omega)) hs (by omega) (by omega), e, Nat.add_sub_cancel_right]

/-- A slab does not fit after `k` slabs, where `q` do. -/
theorem dead_down (hx : x = BitVec.ofNat 64 (q * n)) (hs : s = BitVec.ofNat 64 n) (hlt : q * n < 2 ^ 64) (k : Nat)
    (hk : k < q) (hc : CmpOp.apply .ult .W64 (downs x s k) s = true) : False :=
  have hle : (q - k) * n ≤ q * n := Nat.mul_le_mul_right n (Nat.sub_le q k)
  dead_ult (downs_eq hx hs hlt k (Nat.le_of_lt hk)) hs (Nat.lt_of_le_of_lt hle hlt)
    (Nat.le_mul_of_pos_left n (Nat.sub_pos_of_lt hk)) hc

/-- Less than a slab is left after `k` slabs, where one is. -/
theorem dead_last {k : Nat} (hx : x = BitVec.ofNat 64 ((k + 1) * n)) (hs : s = BitVec.ofNat 64 n)
    (hlt : (k + 1) * n < 2 ^ 64)
    (hc : (!CmpOp.apply .ult .W64 s (downs x s k) && !CmpOp.apply .eq .W64 s (downs x s k)) = true) : False := by
  have e := downs_eq hx hs hlt k (Nat.le_succ k)
  rw [show k + 1 - k = 1 by omega, Nat.one_mul] at e
  have hle : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos k)
  exact dead_ugt hs e (Nat.lt_of_le_of_lt hle hlt) (Nat.le_refl n) hc

/-- `x` less `2 ^ 64 - 8` is `x` plus 8. -/
theorem sub_wrap (hx : x = BitVec.ofNat 64 m) :
    BinOp.apply .sub .W64 x (BitVec.ofNat 64 18446744073709551608) = BitVec.ofNat 64 (m + 8) := by
  rw [sub64, hx, BitVec.sub_eq_add_neg, BitVec.ofNat_add]
  rfl

/-- `chunks_exact`'s counter, one group on. -/
theorem counter_next {e i : Nat} (hx : x = BitVec.ofNat 64 ((e - i) * n)) (hs : s = BitVec.ofNat 64 n) (hi : i < e)
    (hlt : e * n < 2 ^ 64) : BinOp.apply .sub .W64 x s = BitVec.ofNat 64 ((e - (i + 1)) * n) := by
  have hle : (e - i) * n ≤ e * n := Nat.mul_le_mul_right n (Nat.sub_le e i)
  have h : (e - i) * n = (e - (i + 1)) * n + n := by
    rw [show e - i = e - (i + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  rw [sub_val hx hs (by omega) (by omega), h, Nat.add_sub_cancel]

/-- `(x ||| y) >>> 32 = 0`: `x` below `2 ^ 32`. -/
theorem lt32_left (hx : x = BitVec.ofNat 64 m) (hm : m < 2 ^ 64)
    (h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 x y) (BitVec.ofNat 64 32))
      (BitVec.ofNat 64 0) = true) : m < 2 ^ 32 := by
  rw [eq64, shr64 _ _ (by decide), or64, BitVec.or_comm] at h
  have := lt32_of_or _ _ h
  rwa [word_val hx hm] at this

/-- The remainder of a whole number of slabs. -/
theorem rem_zero {w : Width} (hw : w = .W32 ∧ q * n < 2 ^ 32 ∧ x = UnOp.apply .trunc .W32 (BitVec.ofNat 64 (q * n)) ∨
    w = .W64 ∧ q * n < 2 ^ 64 ∧ x = BitVec.ofNat 64 (q * n)) (hs : s = BitVec.ofNat 64 n) (hn : n ≤ q * n) :
    umodW w x s = BitVec.ofNat 64 0 := by
  rcases hw with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩
  · rw [hs, (ProverAsm.Bus.X64.Products.ChunksArith.div32_apply h (Nat.lt_of_le_of_lt hn h)).2, Nat.mul_mod_left]
  · rw [hs, (ProverAsm.Bus.X64.Products.ChunksArith.div64_apply h (Nat.lt_of_le_of_lt hn h)).2, Nat.mul_mod_left]

end

end ProverAsm.Commit.X64.RunLayers
