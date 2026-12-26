module

public import ProverX64V3Clmul.Shim.Start.Insert.Walks
public import ProverX64V3Clmul.Shim.Start.Insert.Ctx
public import ProverX64V3Clmul.Pool.Fixups.Mask

/-!
# The hint map's `insert`: the values of its walks' terms

On numbers: a group's bytes (`byteV_load5`, `byteV_vars`), its masks of `h2` bytes (`grpMsk`),
special bytes (`spMsk`) and `EMPTY` bytes (`emMsk`), the tests of a 16-bit mask (`eval_zero16`),
its lowest set bit (`ctz_spec`) and the mask with it cleared (`eval_clrLow`), the key's comparison
(`eval_zK`), `h2` broadcast (`wbyte_rep8`).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.Fixups (byteV byteV_lt movmskB_getLsbD movmsk_cmpeq_getLsbD movmsk_cmpeq_lt)

public section

/-! ## Bytes -/

theorem wbyte_lt (x : BitVec 64) (q : Nat) : wbyte x q < 256 := Nat.mod_lt _ (by decide)

/-- A byte of `y` repeated. -/
theorem wbyte_rep8 (y : BitVec 8) {t : Nat} (ht : t < 8) : wbyte (rep8bv y) t = y.toNat := by
  unfold wbyte
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    ← BitVec.getLsbD, ← BitVec.getLsbD]
  by_cases hi : i < 8
  · rw [getLsbD_rep8bv _ _ (by omega), show (i + 8 * t) % 8 = i by omega]
    simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact (BitVec.getLsbD_of_ge y i (by omega)).symm

variable [Kraken.Labels] {env : Env}

/-- Byte `q < 16` of region 5's two words is memory's. -/
theorem byteV_load5 {q : Nat} (hq : q < 16) :
    byteV env [.load 5 0 8, .load 5 8 8] q =
      ((env.mem0.get? (env.base 5 + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt [Sym.load 5 0 8, .load 5 8 8] (q / 8) = .load 5 (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt]
  have hb := byteOf_load (env := env) (r := 5) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-- Byte `q < 16` of two ghosts' words. -/
theorem byteV_vars (a : Nat) {q : Nat} (hq : q < 16) :
    byteV env [.var a, .var (a + 1)] q = wbyte (env.vars (a + q / 8)) (q % 8) := by
  rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;>
    simp [byteV, wbyte, vlaneAt, h, Sym.eval]

/-! ## Masks -/

/-- Bit `q` of a 16-byte mask of top bits: byte `q`'s top bit. -/
theorem spMsk_bit (ls : List Sym) (q : Nat) :
    ((movmskB 16 ls).eval env).toNat.testBit q =
      (decide (q < 16) && decide (0x80 ≤ byteV env ls q)) := by
  rw [← BitVec.getLsbD, movmskB_getLsbD (by decide)]
  congr 1
  have := byteV_lt (env := env) ls q
  rw [Bool.eq_iff_iff, decide_eq_true_iff, show (0x80 : Nat) = 2 ^ 7 from rfl]
  constructor
  · intro h
    by_contra hlt
    rw [Nat.testBit_lt_two_pow (by omega)] at h
    cases h
  · intro h
    rw [Nat.testBit, show byteV env ls q >>> 7 = 1 by rw [Nat.shiftRight_eq_div_pow]; omega]
    rfl

theorem msk_lt (ls : List Sym) : ((movmskB 16 ls).eval env).toNat < 2 ^ 16 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
  rw [spMsk_bit]
  simp only [Bool.and_eq_false_iff]
  exact .inl (by simp; omega)

/-- Bit `q` of a byte comparison's mask. -/
theorem cmpMsk_bit (a b : List Sym) (q : Nat) :
    ((movmskB 16 (cmpeqBLanes 2 a b)).eval env).toNat.testBit q =
      (decide (q < 16) && decide (byteV env a q = byteV env b q)) := by
  rw [← BitVec.getLsbD, movmsk_cmpeq_getLsbD]

/-- A byte of all-ones words. -/
theorem byteV_ones {q : Nat} (hq : q < 16) :
    byteV env [.lit 18446744073709551615, .lit 18446744073709551615] q = 255 := by
  have hl : vlaneAt [Sym.lit 18446744073709551615, .lit 18446744073709551615] (q / 8) =
      .lit 18446744073709551615 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> rw [h] <;> rfl
  have ht : q % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [byteV, hl, Sym.eval]
  generalize q % 8 = t at ht ⊢
  interval_cases t <;> rfl

omit [Kraken.Labels] in
theorem lt32_of_lt16 {x : Nat} (h : x < 2 ^ 16) : x < 2 ^ 32 :=
  Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by decide))

omit [Kraken.Labels] in
theorem lt64_of_lt16 {x : Nat} (h : x < 2 ^ 16) : x < 2 ^ 64 :=
  Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by decide))

omit [Kraken.Labels] in
/-- A number below `2 ^ 16` as a word. -/
theorem toNat_ofNat16 {x : Nat} (h : x < 2 ^ 16) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt64_of_lt16 h)

omit [Kraken.Labels] in
theorem low32_eq_zero {x : BitVec 64} (hx : x.toNat < 2 ^ 16) :
    (low .W32 x == 0) = decide (x.toNat = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low]
  simp only [Width.bits]
  rw [show (0 : BitVec 32).toNat = 0 from rfl]
  omega

/-- **The zero test of a 16-bit mask** (`test %r, %r`, `je`). -/
theorem eval_zero16 {X : Sym} (hX : (X.eval env).toNat < 2 ^ 16) :
    (SBool.cmp .eq .W32 (.bin .and .W32 X X) (.lit 0)).eval env = decide ((X.eval env).toNat = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (X.eval env))) = low .W32 (X.eval env) by simp [low, ext],
    show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, low32_eq_zero hX]

/-! ## The lowest bit -/

omit [Kraken.Labels] in
/-- **`tzcnt`'s value**: the lowest set bit of a nonzero mask below `2 ^ 16`. -/
theorem ctz_spec {R : Nat} (hR : R < 2 ^ 16) (h0 : R ≠ 0) :
    let b := (BitVec.ofNat 32 R).ctz.toNat
    R.testBit b = true ∧ (∀ j < b, R.testBit j = false) ∧ b < 16 := by
  intro b
  have hne : BitVec.ofNat 32 R ≠ 0#32 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hb := BitVec.getLsbD_true_ctz_of_ne_zero hne
  have hl := fun j (hj : j < b) ↦ BitVec.getLsbD_false_of_lt_ctz (x := BitVec.ofNat 32 R) hj
  simp only [BitVec.getLsbD_ofNat] at hb hl
  refine ⟨(Bool.and_eq_true _ _ ▸ hb).2, fun j hj ↦ ?_, ?_⟩
  · have := hl j hj
    have hj32 : j < 32 := by
      have := (BitVec.ctz_lt_iff_ne_zero (x := BitVec.ofNat 32 R)).mpr hne
      have : b < 32 := by simpa [b, BitVec.lt_def] using this
      omega
    simpa [hj32] using this
  · by_contra hc
    have h1 := (Bool.and_eq_true _ _ ▸ hb).2
    exact absurd h1 (by
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hR (Nat.pow_le_pow_right (by decide)
        (by omega)))]
      decide)

/-- `tzcnt` of a mask on 32 bits, as a number. -/
theorem eval_ctz {X : Sym} {R : Nat} (hX : X.eval env = BitVec.ofNat 64 R) (hR : R < 2 ^ 16) :
    ((Sym.un .ctz .W32 X).eval env).toNat = (BitVec.ofNat 32 R).ctz.toNat := by
  have hlow : low .W32 (BitVec.ofNat 64 R) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, toNat_ofNat16 hR, BitVec.toNat_ofNat]
  simp only [Sym.eval, UnOp.apply, hX, hlow, toNat_ext]

/-! ## Clearing the lowest bit -/

omit [Kraken.Labels] in
theorem replaceLow_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 16) (y : BitVec 16) :
    (x.replaceLow y).toNat = y.toNat := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.toNat_setWidth]
  change ((BitVec.extractLsb' 16 (64 - 16) x) ++ y).toNat % 2 ^ 64 = y.toNat
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt hx, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (by decide))

theorem eval_r29m1 {R : Nat} (h29 : env.vars 29 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : r29m1.eval env = BitVec.ofNat 64 (R - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  have hn : n < 2 ^ 16 := by omega
  have hadd : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 18446744073709551615 =
      BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add, BitVec.add_assoc,
      show 1#64 + BitVec.ofNat 64 18446744073709551615 = 0#64 from rfl, BitVec.add_zero]
  simp only [r29m1, Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, h29, hadd,
    Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_low, toNat_ofNat16 hn]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (lt32_of_lt16 hn)]

theorem eval_andLow {R : Nat} (h29 : env.vars 29 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : andLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  rw [show andLow.eval env = BinOp.apply .and .W16 (r29m1.eval env) (env.vars 29) from rfl,
    eval_r29m1 h29 h1 hR, h29]
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  have hR1 : R - 1 < 2 ^ 16 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, toNat_low, toNat_ofNat16 hR,
    toNat_ofNat16 hR1, toNat_ofNat16 hand]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt hR, Nat.mod_eq_of_lt hR1]
  exact Nat.and_comm _ _

theorem eval_zB {R : Nat} (h29 : env.vars 29 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : zB.eval env = !decide (R &&& (R - 1) = 0) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show zB.eval env = !CmpOp.apply .eq .W16 (andLow.eval env) (BitVec.ofNat 64 0) from rfl,
    eval_andLow h29 h1 hR]
  congr 1
  rw [CmpOp.apply, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low,
    toNat_low, toNat_ofNat16 hand, toNat_ofNat16 (show 0 < 2 ^ 16 by decide)]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt hand, Nat.zero_mod]

theorem eval_clrLow {R : Nat} (h29 : env.vars 29 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : clrLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  have hR1 : R - 1 < 2 ^ 16 := by omega
  rw [show clrLow.eval env = UnOp.apply .trunc .W32
      (BinOp.apply .merge .W16 (r29m1.eval env) (andLow.eval env)) from rfl,
    eval_r29m1 h29 h1 hR, eval_andLow h29 h1 hR]
  apply BitVec.eq_of_toNat_eq
  rw [UnOp.apply, BinOp.apply, toNat_ext, toNat_low,
    replaceLow_toNat (by rw [toNat_ofNat16 hR1]; exact hR1), toNat_low, toNat_ofNat16 hand]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt hand, Nat.mod_eq_of_lt (lt32_of_lt16 hand)]

omit [Kraken.Labels] in
/-- `R` with its lowest set bit `b` cleared. -/
theorem testBit_and_sub_one {R b : Nat} (hb : R.testBit b = true)
    (hlow : ∀ j < b, R.testBit j = false) (j : Nat) :
    (R &&& (R - 1)).testBit j = (R.testBit j && decide (j ≠ b)) := by
  have hmod : R % 2 ^ (b + 1) = 2 ^ b := Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hi : i < b + 1
    · rcases Nat.lt_or_ge i b with h | h
      · simp [hi, hlow i h, show b ≠ i by omega]
      · have : i = b := by omega
        subst this
        simp [hb]
    · simp [hi, show b ≠ i by omega]
  have hR : R = 2 ^ (b + 1) * (R / 2 ^ (b + 1)) + 2 ^ b := by
    have := Nat.div_add_mod R (2 ^ (b + 1))
    omega
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hR1 : R - 1 = 2 ^ (b + 1) * (R / 2 ^ (b + 1)) + (2 ^ b - 1) := by omega
  have hlt1 : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.testBit_and, hR1]
  conv => lhs; arg 1; rw [hR]
  conv => rhs; arg 1; rw [hR]
  rw [Nat.testBit_two_pow_mul_add _ hlt1, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < b + 1
  · simp only [hj, ↓reduceIte]
    by_cases hjb : j = b
    · subst hjb; simp
    · simp [hjb, Ne.symm hjb]
  · simp only [hj, ↓reduceIte, Bool.and_self]
    simp [show j ≠ b by omega]

omit [Kraken.Labels] in
theorem and_sub_one_lt {R : Nat} (h : R ≠ 0) : R &&& (R - 1) < R :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

/-! ## The key -/

omit [Kraken.Labels] in
/-- The low 32 bits of a number below `2 ^ 32`. -/
theorem toNat_low32 {x : Nat} (hx : x < 2 ^ 32) : (low .W32 (BitVec.ofNat 64 x)).toNat = x := by
  rw [toNat_low, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hx (Nat.pow_lt_pow_right (by decide) (by decide)))]
  exact Nat.mod_eq_of_lt hx

/-- **The key's comparison**: EDX's low 32 bits against the bucket's `u32`. -/
theorem eval_zK {key kI : Nat} (hrdx : key32.eval env = BitVec.ofNat 64 key) (hk : key < 2 ^ 32)
    (hl : env.load 5 0 4 = BitVec.ofNat 64 kI) (hkI : kI < 2 ^ 32) :
    zK.eval env = decide (key = kI) := by
  show CmpOp.apply .eq .W32 (key32.eval env) (env.load 5 0 4) = _
  rw [CmpOp.apply, hrdx, hl, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
    toNat_low32 hk, toNat_low32 hkI]

/-- Byte `q` of a lane repeated. -/
theorem byteV_dup (a : Nat) (q : Nat) (hq : q < 16) :
    byteV env [.var a, .var a] q = wbyte (env.vars a) (q % 8) := by
  rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;>
    simp [byteV, wbyte, vlaneAt, h, Sym.eval]

/-- A byte of a word, as `byteOf`. -/
theorem wbyte_eq (x : BitVec 64) (t : Nat) : wbyte x t = (byteOf x t).toNat := by
  unfold wbyte byteOf
  rw [UInt8.toNat_ofNat']

end

end ProverX64V3Clmul.Shim.Start.Insert
