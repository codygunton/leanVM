module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Lemmas
public import Elf.X64.Sym.ReplaceLow
public import ProverAsm.Commit.X64.Arith
public import ProverAsm.Runtime.HashTable
public import ProverX64V3Clmul.Pool.Fixups.Mask

/-!
# `fallible_with_capacity`, x86v3clmul: its values

The code's sizes for `x` entries of `s` bytes, as terms of the registers that hold them:

- the bucket count: `smallS` for `x < 15`; else `bigS`, `next_power_of_two(8 x / 7)`: the division by a multiply-high by `M7`, the
  power by `lzcnt` of the quotient less one and a shift of all ones. `BkOk x b`: `b` buckets are a power of two of at least 4 and at
  most `2^62` that holds `x` entries.
- the block of `b` buckets: `xS` the entries' bytes rounded up to 16, `tS` with the control bytes (`nbN`), `capS` the new `growth_left`.
- `halfB`, `needB`: what `reserve_rehash` computes from its table before the call.
- the checks: `mulGt` the entries' bytes, `layC` the layout.
-/

namespace ProverX64V3Clmul.Execute.CapFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.HashTable
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)

@[expose] public section

/-- The multiply-high constant of the division by 7, `⌈2^67 / 7⌉ - 2^64`. -/
abbrev M7 : Nat := 2635249153387078803

/-- **`b` buckets hold `x` entries**: a power of two from 4 to `2^62`, at most `4 x + 8`. -/
def BkOk (x b : Nat) : Prop := (∃ e, b = 2 ^ e ∧ 2 ≤ e ∧ e ≤ 62) ∧ x ≤ capOf (b - 1) ∧ b ≤ 4 * x + 8

/-- The block's size. -/
def nbN (s n : Nat) : Nat := ctrlOff s n + n + 16

/-- The buckets' bytes, rounded up to 16. -/
def xS (s b : Sym) : Sym := .bin .and .W64 (.bin .add .W64 (.lit 15) (.bin .mul .W64 s b)) (.lit 18446744073709551600)

/-- The control bytes' count. -/
def nS (b : Sym) : Sym := .bin .add .W64 b (.lit 16)

/-- The block's size. -/
def tS (s b : Sym) : Sym := .bin .add .W64 (xS s b) (nS b)

/-- `bucket_mask_to_capacity(b - 1)` as the code computes it. -/
def capS (b : Sym) : Sym :=
  .ite (.cmp .ult .W64 b (.lit 9)) (.bin .add .W64 b (.lit 18446744073709551615))
    (.bin .sub .W64 (.bin .and .W64 b (.lit 18446744073709551608)) (.bin .shr .W64 b (.lit 3)))

/-- `8 x`. -/
def yS (x : Sym) : Sym := .bin .shl .W64 x (.lit 3)

/-- `8 x M7 / 2^64`. -/
def hS (x : Sym) : Sym := .bin .mulhi .W64 (.lit 2635249153387078803) (yS x)

/-- `8 x / 7`, less one. -/
def uS (x : Sym) : Sym :=
  .bin .sub .W64 (.bin .shr .W64 (.bin .add .W64 (hS x) (.bin .shr .W64 (.bin .sub .W64 (yS x) (hS x)) (.lit 1))) (.lit 2)) (.lit 1)

/-- The bucket count for `x ≥ 15`. -/
def bigS (x : Sym) : Sym :=
  .bin .add .W64 (.bin .shr .W64 (.lit 18446744073709551615) (.un .clz .W64 (uS x))) (.lit 1)

/-- The bucket count for `x < 15`. -/
def smallS (x : Sym) : Sym :=
  .ite (SBool.cmp .ult .W64 x (.lit 4)).not
    (.bin .add .W64 (.lit 8) (.bin .and .W32 (.un .trunc .W32 x) (.lit 8))) (.lit 4)

/-- `x` is above `n`, as `ja` and `seta` check it. -/
def gtS (x : Sym) (n : Nat) : SBool := (SBool.cmp .ult .W64 x (.lit n)).not.and (SBool.cmp .eq .W64 x (.lit n)).not

/-- The layout's check: no carry and at most `isize::MAX - 15`. -/
def layC (s b : Sym) : SBool :=
  .cmp .eq .W8 (.bin .or .W8
    (.bin .merge .W8 (.lit 9223372036854775792) (.ite (gtS (tS s b) 9223372036854775792) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.reg .rcx) (.ite (.cmp .addC .W64 (xS s b) (nS b)) (.lit 1) (.lit 0)))) (.lit 0)

/-- `capS`'s value. -/
def capB (b : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .ult .W64 b (BitVec.ofNat 64 9) then
    BinOp.apply .add .W64 b (BitVec.ofNat 64 18446744073709551615)
  else BinOp.apply .sub .W64 (BinOp.apply .and .W64 b (BitVec.ofNat 64 18446744073709551608))
    (BinOp.apply .shr .W64 b (BitVec.ofNat 64 3))

/-- `smallS`'s value. -/
def smallB (x : BitVec 64) : BitVec 64 :=
  if (!CmpOp.apply .ult .W64 x (BitVec.ofNat 64 4)) then
    BinOp.apply .add .W64 (BitVec.ofNat 64 8)
      (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 8))
  else BitVec.ofNat 64 4

/-! ## What `reserve_rehash` asks for -/

/-- The capacity of a table of more than 8 buckets, as `reserve_rehash` computes it from the mask. -/
def bigB (M : BitVec 64) : BitVec 64 :=
  BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 M (BitVec.ofNat 64 1)) (BitVec.ofNat 64 18446744073709551608))
    (BinOp.apply .shr .W64 (BinOp.apply .add .W64 M (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3))

/-- Whether half the capacity of the mask `M` holds `A` more entries than `I`. -/
def halfB (M I A : BitVec 64) : Bool :=
  let c := BinOp.apply .shr .W64 (if CmpOp.apply .ult .W64 M (BitVec.ofNat 64 8) = true then M else bigB M) (BitVec.ofNat 64 1)
  CmpOp.apply .ult .W64 (BinOp.apply .add .W64 I A) c || CmpOp.apply .eq .W64 (BinOp.apply .add .W64 I A) c

/-- The capacity to ask for: one more than the old one, or `A` more entries. -/
def needB (M I A : BitVec 64) : BitVec 64 :=
  let c := if CmpOp.apply .ult .W64 M (BitVec.ofNat 64 8) = true then BinOp.apply .add .W64 M (BitVec.ofNat 64 1)
    else BinOp.apply .add .W64 (bigB M) (BitVec.ofNat 64 1)
  let i := BinOp.apply .add .W64 I A
  if (CmpOp.apply .ult .W64 c i || CmpOp.apply .eq .W64 c i) = true then i else c

end

public section

theorem add64 {x y : BitVec 64} : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem and64 {x y : BitVec 64} : BinOp.apply .and .W64 x y = x &&& y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem sub64 {x y : BitVec 64} : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ofNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem eq_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, ofNat_self]

theorem toNat_lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A sum of 64-bit values not wrapping. -/
theorem toNat_add_of {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

/-- A 64-bit value less `n`, `n` at most it. -/
theorem toNat_sub_ofNat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have hx := x.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A difference that does not wrap around. -/
theorem toNat_sub_le {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

/-- `x &&& (2^k - 2^s)`: `x`'s bits from `s` on, `x` below `2^k`. -/
theorem and_high {x s k : Nat} (hsk : s ≤ k) (h : x < 2 ^ k) : x &&& (2 ^ k - 2 ^ s) = x / 2 ^ s * 2 ^ s := by
  have e2 : 2 ^ k - 2 ^ s = (2 ^ (k - s) - 1) <<< s := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hsk]
  rw [e2, ← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : s ≤ i
  · simp only [ge_iff_le, hi, decide_true, Bool.true_and, show s + (i - s) = i by omega]
    by_cases h2 : i - s < k - s
    · simp [h2]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

theorem shr_nat (x : BitVec 64) {n : Nat} (hn : n < 64) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat / 2 ^ n := by
  have h1 : BinOp.apply .shr .W64 x (BitVec.ofNat 64 n) = x >>> n := by
    simp only [BinOp.apply, low_W64, ext_W64, ProverX64V3Clmul.Pool.Fixups.shiftCount_lit hn]; rfl
  rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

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

/-- **The layout's check**: neither flag. -/
theorem layout {c d : Bool} {r : BitVec 64}
    (h : CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775792)
        (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 r (if d = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = true) : c = false ∧ d = false := by
  have e : ∀ v y : BitVec 64, low .W8 (BinOp.apply .merge .W8 v y) = low .W8 y := fun v y ↦ by
    show BitVec.setWidth 8 (v.replaceLow (y.setWidth 8)) = y.setWidth 8
    exact setWidth_replaceLow _ _
  have h' : (low .W8 (ext .W8 (low .W8 (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) |||
      low .W8 (if d = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) ==
        low .W8 (BitVec.ofNat 64 0)) = true := by
    refine Eq.trans ?_ h
    show _ = (low .W8 (ext .W8 (low .W8 _ ||| low .W8 _)) == _)
    rw [e, e]
  revert h'
  cases c <;> cases d <;> decide

/-- `layout`'s converse. -/
theorem layout_of {c d : Bool} {r : BitVec 64} (hc : c = false) (hd : d = false) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775792)
        (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 r (if d = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = true := by
  subst hc hd
  have e : ∀ v y : BitVec 64, low .W8 (BinOp.apply .merge .W8 v y) = low .W8 y := fun v y ↦ by
    show BitVec.setWidth 8 (v.replaceLow (y.setWidth 8)) = y.setWidth 8
    exact setWidth_replaceLow _ _
  show (low .W8 (ext .W8 (low .W8 _ ||| low .W8 _)) == low .W8 (BitVec.ofNat 64 0)) = true
  rw [e, e]
  decide

/-- The code's `growth_left` and mask, checked for each power of two from `4` to `2^62`. -/
private theorem cap_table : ∀ e : Fin 61,
    (capB (BitVec.ofNat 64 (2 ^ (e.val + 2)))).toNat = capOf (2 ^ (e.val + 2) - 1) ∧
    (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ (e.val + 2))) (BitVec.ofNat 64 18446744073709551615)).toNat =
      2 ^ (e.val + 2) - 1 := by
  decide +kernel

/-- **The `growth_left` the code writes** is `capOf` of the mask, and the mask `buckets - 1`. -/
theorem cap_val {x : Nat} {b : BitVec 64} (h : BkOk x b.toNat) :
    (capB b).toNat = capOf (b.toNat - 1) ∧
      (BinOp.apply .add .W64 b (BitVec.ofNat 64 18446744073709551615)).toNat = b.toNat - 1 := by
  obtain ⟨⟨e, he, h2, h62⟩, -⟩ := h
  have ht := cap_table ⟨e - 2, by omega⟩
  simp only [Nat.sub_add_cancel h2] at ht
  rw [eq_ofNat he, toNat_lt64 (Nat.pow_lt_pow_right (by decide) (by omega))]
  exact ht

/-- The small bucket counts, checked. -/
private theorem small_table : ∀ n : Fin 15, 1 ≤ n.val →
    ((smallB (BitVec.ofNat 64 n.val)).toNat = 4 ∨ (smallB (BitVec.ofNat 64 n.val)).toNat = 8 ∨
      (smallB (BitVec.ofNat 64 n.val)).toNat = 16) ∧
    n.val ≤ capOf ((smallB (BitVec.ofNat 64 n.val)).toNat - 1) ∧
    (smallB (BitVec.ofNat 64 n.val)).toNat ≤ 4 * n.val + 8 := by
  decide +kernel

/-- A product that fits. -/
theorem mulC_of {x y : BitVec 64} (h : x.toNat * y.toNat < 2 ^ 64) : CmpOp.apply .mulC .W64 x y = false := by
  simp only [CmpOp.apply, low_W64, bne_eq_false_iff_eq, BitVec.unsigned]
  have h1 : (x * y).toNat = x.toNat * y.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]
  exact_mod_cast h1

/-- A sum that fits. -/
theorem addC_of {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) : CmpOp.apply .addC .W64 x y = false := by
  simp only [CmpOp.apply, low_W64, bne_eq_false_iff_eq, BitVec.unsigned]
  have h1 : (x + y).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
  exact_mod_cast h1

/-- **The empty table** always gets a new block, for the entries that are asked for. -/
theorem need_empty {A : BitVec 64} (h : A ≠ 0) : halfB 0 0 A = false ∧ needB 0 0 A = A := by
  have hA := BitVec.toNat_pos_of_ne_zero h
  have h1 : BinOp.apply .add .W64 (0 : BitVec 64) A = A := add64.trans (BitVec.zero_add A)
  have h2 : BinOp.apply .shr .W64 (if CmpOp.apply .ult .W64 (0 : BitVec 64) (BitVec.ofNat 64 8) = true then (0 : BitVec 64) else bigB 0)
      (BitVec.ofNat 64 1) = 0#64 := by decide +kernel
  have h3 : (if CmpOp.apply .ult .W64 (0 : BitVec 64) (BitVec.ofNat 64 8) = true then BinOp.apply .add .W64 (0 : BitVec 64) (BitVec.ofNat 64 1)
      else BinOp.apply .add .W64 (bigB 0) (BitVec.ofNat 64 1)) = 1#64 := by decide +kernel
  have h4 : (1#64).toNat = 1 := rfl
  have h5 : (0#64).toNat = 0 := rfl
  refine ⟨?_, ?_⟩
  · unfold halfB
    dsimp only
    rw [h1, h2, ult_toNat, eq_toNat, h5, decide_eq_false (by omega), decide_eq_false (by omega)]
    rfl
  · unfold needB
    dsimp only
    rw [h1, h3, ult_toNat, eq_toNat, h4]
    refine ite_eq_left ?_
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega

/-- **The bucket count for `1 ≤ x < 15`** holds `x` entries. -/
theorem small_ok {x : BitVec 64} (h1 : 1 ≤ x.toNat) (h15 : x.toNat < 15) :
    BkOk x.toNat (smallB x).toNat := by
  obtain ⟨h, hc⟩ := small_table ⟨x.toNat, h15⟩ h1
  simp only [ofNat_self] at h hc
  refine ⟨?_, hc⟩
  rcases h with h | h | h
  · exact ⟨2, h, by decide, by decide⟩
  · exact ⟨3, h, by decide, by decide⟩
  · exact ⟨4, h, by decide, by decide⟩

theorem mulhi_nat (x y : BitVec 64) :
    (BinOp.apply .mulhi .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hlt : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.isLt y.isLt)
  have h1 : BinOp.apply .mulhi .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
    simp [BinOp.apply, low, ext]
    simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow]; norm_cast
  rw [h1, toNat_lt64 hlt]

section
variable [Kraken.Labels]

/-! ## The branch conditions -/

theorem gt_false {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64)
    (hc : ((SBool.cmp .ult .W64 a (.lit n)).not.and (SBool.cmp .eq .W64 a (.lit n)).not).eval env =
      false) : (a.eval env).toNat ≤ n := by
  simp only [SBool.eval, Sym.eval, ult_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  revert hc
  by_cases h1 : (a.eval env).toNat < n <;> by_cases h2 : (a.eval env).toNat = n <;> simp [h1, h2]
  omega

theorem gt_of {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64) (h : (a.eval env).toNat ≤ n) :
    ((SBool.cmp .ult .W64 a (.lit n)).not.and (SBool.cmp .eq .W64 a (.lit n)).not).eval env = false := by
  simp only [SBool.eval, Sym.eval, ult_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rcases Nat.lt_or_eq_of_le h with h | h <;> simp [h]

theorem nult_true {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64)
    (hc : (SBool.cmp .ult .W64 a (.lit n)).not.eval env = true) : n ≤ (a.eval env).toNat := by
  simp only [SBool.eval, Sym.eval, ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  revert hc
  by_cases h1 : (a.eval env).toNat < n <;> simp [h1]
  omega

theorem nult_false {env : Env} {a : Sym} {n : Nat} (hn : n < 2 ^ 64)
    (hc : (SBool.cmp .ult .W64 a (.lit n)).not.eval env = false) : (a.eval env).toNat < n := by
  simp only [SBool.eval, Sym.eval, ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hc
  revert hc
  by_cases h1 : (a.eval env).toNat < n <;> simp [h1]

/-- `x` is at most `y`, as `jbe` checks it. -/
theorem le_eval {env : Env} {x y : Sym} : (SBool.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)).eval env =
    decide ((x.eval env).toNat ≤ (y.eval env).toNat) := by
  simp only [SBool.eval, ult_toNat, eq_toNat]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-! ## The values -/

section
variable {env : Env} {x y : Sym} {s n : Nat} (hs : (x.eval env).toNat = s) (hn : (y.eval env).toNat = n)

include hs hn in
theorem mul_val (h : s * n < 2 ^ 64) : ((Sym.bin .mul .W64 x y).eval env).toNat = s * n := by
  show (BinOp.apply .mul .W64 (x.eval env) (y.eval env)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_mul, hs, hn, Nat.mod_eq_of_lt h]

include hs hn in
theorem x_val (h : s * n ≤ 2 ^ 64 - 16) : ((xS x y).eval env).toNat = ctrlOff s n := by
  have hm := mul_val hs hn (by omega)
  show (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 15)
    ((Sym.bin .mul .W64 x y).eval env)) (BitVec.ofNat 64 18446744073709551600)).toNat = _
  have h15 : (BitVec.ofNat 64 15).toNat = 15 := rfl
  rw [and64, add64, BitVec.toNat_and, toNat_add_of (by rw [hm, h15]; omega), hm, h15,
    show (BitVec.ofNat 64 18446744073709551600).toNat = 2 ^ 64 - 2 ^ 4 from rfl,
    and_high (by decide) (by omega), Nat.add_comm]
  rfl

include hn in
theorem n_val (h : n + 16 < 2 ^ 64) : ((nS y).eval env).toNat = n + 16 := by
  show (BinOp.apply .add .W64 (y.eval env) (BitVec.ofNat 64 16)).toNat = _
  have h16 : (BitVec.ofNat 64 16).toNat = 16 := rfl
  rw [add64, toNat_add_of (by rw [hn, h16]; omega), hn, h16]

include hs hn in
theorem t_val (h : s * n ≤ 2 ^ 64 - 16) (h' : n + 16 < 2 ^ 64) (h2 : ctrlOff s n + (n + 16) < 2 ^ 64) :
    ((tS x y).eval env).toNat = nbN s n := by
  have hx := x_val hs hn h
  have hn' := n_val hn h'
  show (BinOp.apply .add .W64 ((xS x y).eval env) ((nS y).eval env)).toNat = _
  rw [add64, toNat_add_of (by rw [hx, hn']; exact h2), hx, hn']
  unfold nbN; omega

include hs hn in
theorem ctrl_val (h : s * n ≤ 2 ^ 64 - 16) :
    (xS x y).eval env = BitVec.ofNat 64 (ctrlOff s n) := by
  exact eq_ofNat (x_val hs hn h)

end

/-- **The bucket count for `x ≥ 15`** holds `x` entries. -/
theorem big_ok {env : Env} {x : Sym} (h15 : 15 ≤ (x.eval env).toNat) (h61 : (x.eval env).toNat < 2 ^ 61) :
    BkOk (x.eval env).toNat ((bigS x).eval env).toNat := by
  generalize hx : (x.eval env).toNat = n at h15 h61 ⊢
  have e1 : ((yS x).eval env).toNat = 8 * n := by
    show (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 3)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl, BitVec.toNat_shiftLeft, hx,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have e2 : ((hS x).eval env).toNat = 8 * n * M7 / 2 ^ 64 := by
    show (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 M7) ((yS x).eval env)).toNat = _
    rw [mulhi_nat, e1, toNat_lt64 (by decide), Nat.mul_comm]
  obtain ⟨h, hh⟩ : ∃ h, h = 8 * n * M7 / 2 ^ 64 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (h + (8 * n - h) / 2) / 4 := ⟨_, rfl⟩
  rw [← hh] at e2
  obtain ⟨hlt, hq, h17, h62, h2n⟩ := quot7 h15 h61 hh ht
  have h1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
  have e3 : ((Sym.bin .sub .W64 (yS x) (hS x)).eval env).toNat = 8 * n - h := by
    show (BinOp.apply .sub .W64 ((yS x).eval env) ((hS x).eval env)).toNat = _
    rw [sub64, toNat_sub_le (by omega), e1, e2]
  have e4 : ((Sym.bin .shr .W64 (.bin .sub .W64 (yS x) (hS x)) (.lit 1)).eval env).toNat = (8 * n - h) / 2 := by
    show (BinOp.apply .shr .W64 ((Sym.bin .sub .W64 (yS x) (hS x)).eval env) (BitVec.ofNat 64 1)).toNat = _
    rw [shr_nat _ (by decide), e3, Nat.pow_one]
  have e5 : ((Sym.bin .add .W64 (hS x) (.bin .shr .W64 (.bin .sub .W64 (yS x) (hS x)) (.lit 1))).eval env).toNat =
      h + (8 * n - h) / 2 := by
    show (BinOp.apply .add .W64 ((hS x).eval env)
      ((Sym.bin .shr .W64 (.bin .sub .W64 (yS x) (hS x)) (.lit 1)).eval env)).toNat = _
    rw [add64, toNat_add_of (by rw [e2, e4]; omega), e2, e4]
  have e6 : ((uS x).eval env).toNat = t - 1 := by
    show (BinOp.apply .sub .W64 (BinOp.apply .shr .W64
      ((Sym.bin .add .W64 (hS x) (.bin .shr .W64 (.bin .sub .W64 (yS x) (hS x)) (.lit 1))).eval env)
      (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1)).toNat = _
    have e : (BinOp.apply .shr .W64 ((Sym.bin .add .W64 (hS x) (.bin .shr .W64 (.bin .sub .W64 (yS x) (hS x))
        (.lit 1))).eval env) (BitVec.ofNat 64 2)).toNat = t := by
      rw [shr_nat _ (by decide), e5, ht]
      rfl
    rw [sub64, toNat_sub_ofNat (by rw [e]; omega), e]
  have hu : (uS x).eval env ≠ 0#64 := fun h0 ↦ by
    have := congrArg BitVec.toNat h0
    rw [e6] at this
    have : t - 1 = 0 := this
    omega
  have e7 := ones_clz hu
  rw [e6] at e7
  have hp := pow_ok hq h17 h62 h2n
  obtain ⟨⟨e, he, -, he62⟩, -⟩ := id hp
  have hlt' : 2 ^ (Nat.log2 (t - 1) + 1) < 2 ^ 64 := by
    rw [he]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h1p : 1 ≤ 2 ^ (Nat.log2 (t - 1) + 1) := Nat.one_le_two_pow
  have e8 : ((bigS x).eval env).toNat = 2 ^ (Nat.log2 (t - 1) + 1) := by
    show (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615)
      (UnOp.apply .clz .W64 ((uS x).eval env))) (BitVec.ofNat 64 1)).toNat = _
    rw [add64, toNat_add_of (by rw [e7, h1]; omega), e7, h1]
    omega
  rw [e8]
  exact hp

end

end

end ProverX64V3Clmul.Execute.CapFn
