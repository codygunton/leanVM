module

public import ProverX64V3Clmul.Hash.StepCalls

/-!
# `fallible_with_capacity`, x86v3clmul: the bucket count

`capacity_to_buckets(x)` for `x ≥ 15` is `next_power_of_two(8 x / 7)`: the division by a multiply-high by
`M7`, the power by `lzcnt` of the quotient less one and a shift of all ones. `BkOk x b`: `b` buckets are a
power of two of at least 4 and at most `2^62` that holds `x` entries.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.HashTable

@[expose] public section

/-- The multiply-high constant of the division by 7, `⌈2^67 / 7⌉ - 2^64`. -/
abbrev M7 : Nat := 2635249153387078803

/-- **`b` buckets hold `x` entries**: a power of two from 4 to `2^62`, at most `4 x + 8`. -/
def BkOk (x b : Nat) : Prop := (∃ e, b = 2 ^ e ∧ 2 ≤ e ∧ e ≤ 62) ∧ x ≤ capOf (b - 1) ∧ b ≤ 4 * x + 8

end

public section

/-- The code's quotient `8 n / 7`. -/
theorem quot7 {n : Nat} (h15 : 15 ≤ n) (h61 : n < 2 ^ 61) {h t : Nat} (hh : h = 8 * n * M7 / 2 ^ 64)
    (ht : t = (h + (8 * n - h) / 2) / 4) : h < 8 * n ∧ 8 * n / 7 ≤ t ∧ 17 ≤ t ∧
      t < 2 ^ 62 ∧ t ≤ 2 * n := by
  have hh' : h = 8 * n * 2635249153387078803 / 18446744073709551616 := hh
  have h1 : h < 8 * n := by omega
  have h2 : 8 * n / 7 ≤ h := by omega
  omega

/-- **The power of two above** holds `n` entries. -/
theorem pow_ok {n t : Nat} (hq : 8 * n / 7 ≤ t) (h17 : 17 ≤ t) (h62 : t < 2 ^ 62)
    (h2n : t ≤ 2 * n) :
    BkOk n (2 ^ (Nat.log2 (t - 1) + 1)) := by
  have h0 : t - 1 ≠ 0 := by omega
  have hL4 : 4 ≤ Nat.log2 (t - 1) := (Nat.le_log2 h0).mpr (by omega)
  have hL : Nat.log2 (t - 1) < 62 := (Nat.log2_lt h0).mpr (by omega)
  have hlt : t - 1 < 2 ^ (Nat.log2 (t - 1) + 1) := Nat.lt_log2_self
  have hle : 2 ^ Nat.log2 (t - 1) ≤ t - 1 := Nat.log2_self_le h0
  generalize Nat.log2 (t - 1) = L at *
  refine ⟨⟨L + 1, rfl, by omega, by omega⟩, ?_, by rw [Nat.pow_succ]; omega⟩
  have h8 : 2 ^ (L + 1) = 8 * 2 ^ (L - 2) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
  have h4 : 2 ^ 2 ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold capOf
  rw [h8] at hlt ⊢
  rw [ite_eq_right (by omega)]
  omega

/-- All ones shifted by `lzcnt u`: the power of two above `u`, less one. -/
theorem ones_clz {u : BitVec 64} (h : u ≠ 0#64) :
    (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (UnOp.apply .clz .W64 u)).toNat =
      2 ^ (Nat.log2 u.toNat + 1) - 1 := by
  have hx : u.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
  have hc : u.clz.toNat < 64 := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr h)
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) h
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := u)
  have hl : Nat.log2 u.toNat = 63 - u.clz.toNat :=
    (Nat.log2_eq_iff hx).mpr ⟨h1, by rw [show 63 - u.clz.toNat + 1 = 64 - u.clz.toNat by omega]; exact h2⟩
  have hu : UnOp.apply .clz .W64 u = BitVec.ofNat 64 u.clz.toNat := by
    simp only [UnOp.apply, low_W64, ext_W64, ofNat_self]
  rw [hu, shr_nat _ hc, hl, show 63 - u.clz.toNat + 1 = 64 - u.clz.toNat by omega,
    show (BitVec.ofNat 64 18446744073709551615).toNat = 2 ^ 64 - 1 from rfl]
  have hpq : 2 ^ (64 - u.clz.toNat) * 2 ^ u.clz.toNat = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hq : 1 ≤ 2 ^ u.clz.toNat := Nat.one_le_two_pow
  have hpp : 1 ≤ 2 ^ (64 - u.clz.toNat) := Nat.one_le_two_pow
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, hpq, Nat.one_mul]; omega
  · rw [Nat.sub_add_cancel hpp, hpq]; omega

/-- **The `growth_left` the code writes** is `capOf` of the mask. -/
theorem grow_eval {x n : Nat} {b : BitVec 64} (h : BkOk x n) (hb : b.toNat = n) :
    (b - BitVec.ofNat 64 1).toNat = n - 1 ∧
      (BinOp.apply .sub .W64 (BinOp.apply .and .W64 b (BitVec.ofNat 64 18446744073709551608))
        (BinOp.apply .shr .W64 b (BitVec.ofNat 64 3))).toNat = n / 8 * 7 ∧
      capOf (n - 1) = if n < 9 then n - 1 else n / 8 * 7 := by
  obtain ⟨⟨e, he, h2, h62⟩, -⟩ := h
  have h4 : 2 ^ 2 ≤ n := by rw [he]; exact Nat.pow_le_pow_right (by decide) h2
  have hlt := b.isLt
  have h1 : (BinOp.apply .and .W64 b (BitVec.ofNat 64 18446744073709551608)).toNat = n / 8 * 8 := by
    rw [and64, BitVec.toNat_and, hb]
    exact and_high (s := 3) (k := 64) (by decide) (by omega)
  have h3 := shr_nat b (n := 3) (by decide)
  rw [hb] at h3
  refine ⟨by rw [toNat_sub_ofNat (by omega), hb], ?_, ?_⟩
  · rw [sub64, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1, h3]; omega)), h1, h3]
    omega
  · unfold capOf
    rw [Nat.sub_add_cancel (by omega)]
    split <;> split <;> omega

end

end ProverX64V3Clmul.Hash
