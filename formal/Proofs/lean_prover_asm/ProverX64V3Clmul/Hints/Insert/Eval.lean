module

public import ProverX64V3Clmul.Hints.Insert.Exec
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Pool.Basic

/-!
# The values `Index::insert`'s walks compute (x86-64)

The home slot (`homeS`), the tag bit, the next slot of the probe (`nextS`), each as the model's
(`home`, `Index.vacant`), for a slot count `n = 2^e`.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints LeanVM.Parameters

public section

/-! ## Bit vectors -/

theorem twoPow_ctz {e : Nat} (he : e < 64) : (BitVec.ofNat 64 (2 ^ e)).ctz.toNat = e := by
  have hx : BitVec.ofNat 64 (2 ^ e) = BitVec.twoPow 64 e := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]
  rw [hx]
  have hne : BitVec.twoPow 64 e ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) he)] at this
    exact absurd this (Nat.pow_pos (by decide)).ne'
  have h1 := BitVec.getLsbD_true_ctz_of_ne_zero hne
  rw [BitVec.getLsbD_twoPow] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.2.symm

theorem low8_replaceLow (v : BitVec 64) (y : BitVec 8) : low .W8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low, Width.bits, BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  have hi8 : i < 8 := hi
  rw [BitVec.getLsbD_eq_getElem hi8, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi8, show i < 64 by omega]
  exact h

/-- The tag byte: the old byte or one bit `s < 8`. -/
theorem or_bit (b : BitVec 64) {s : Nat} (hs : s < 8) :
    byteOf (ext .W8 (low .W8 b ||| (1#8 <<< s))) 0 = UInt8.ofNat b.toNat ||| (1 : UInt8) <<< s.toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  simp only [byteOf, ext, low, Width.bits, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [UInt8.toBitVec_ofNat', UInt8.toBitVec_or, UInt8.toBitVec_ofNat', BitVec.ofNat_toNat,
    BitVec.ofNat_toNat]
  interval_cases s <;> simp

/-- The home slot's form: `n - 1` and the mix's 32 bits. -/
theorem homeBV (n y : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (n + BitVec.ofNat 64 18446744073709551615))) &&& BitVec.setWidth 32 (y.ushiftRight 32))) =
      (n - 1#64) &&& (y >>> 32) := by
  have hm : n + BitVec.ofNat 64 18446744073709551615 = n - 1#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.ushiftRight_eq]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, decide_false, Bool.false_and, Bool.and_false]
    rw [BitVec.getLsbD_of_ge y (32 + i) (by omega), Bool.and_false]

/-- The mix, as a bit vector. -/
theorem mix_eq (x : K) :
    mix x = ((x.lane.toBitVec * BitVec.ofNat 64 11400714819323198485).ushiftRight 32).toNat := by
  unfold mix
  rfl

variable [Kraken.Labels]

/-- **The home slot** the code computes is the model's, for `n = 2^e` slots. -/
theorem homeS_eval {env : Env} {n : Nat} {x : K} (hn : env.vars 21 = BitVec.ofNat 64 n)
    (hx : env.vars Reg64.rsi.idx = x.lane.toBitVec) (hpow : ∃ e, 0 < e ∧ n = 2 ^ e)
    (hn64 : n < 2 ^ 64) : homeS.eval env = BitVec.ofNat 64 (home n x).1 := by
  simp only [homeS, maskS, mixS, nS, xS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hn, hx]
  show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.ofNat 64 n + BitVec.ofNat 64 18446744073709551615))) &&&
      BitVec.setWidth 32 (BitVec.ushiftRight _ 32)) = _
  rw [homeBV, BitVec.mul_comm]
  obtain ⟨e, he, rfl⟩ := hpow
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [home]
  rw [mix_eq, Nat.land_comm]
  have hb : ((x.lane.toBitVec * BitVec.ofNat 64 11400714819323198485).ushiftRight 32).toNat &&&
      (2 ^ e - 1) < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left (BitVec.isLt _)
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hn64]
  congr 1
  · show (2 ^ 64 - 1 % 2 ^ 64 + 2 ^ e) % 2 ^ 64 = 2 ^ e - 1
    omega

/-- **The home slot** the code computes from a slot count `N` is the model's, for `n = 2^e` slots. -/
theorem homeOf_eval {env : Env} {n : Nat} {x : K} {N : Sym} (hn : N.eval env = BitVec.ofNat 64 n)
    (hx : env.vars Reg64.rsi.idx = x.lane.toBitVec) (hpow : ∃ e, 0 < e ∧ n = 2 ^ e)
    (hn64 : n < 2 ^ 64) : (homeOf N).eval env = BitVec.ofNat 64 (home n x).1 := by
  simp only [homeOf, mixS, xS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hn, hx]
  show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.ofNat 64 n + BitVec.ofNat 64 18446744073709551615))) &&&
      BitVec.setWidth 32 (BitVec.ushiftRight _ 32)) = _
  rw [homeBV, BitVec.mul_comm]
  obtain ⟨e, he, rfl⟩ := hpow
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [home]
  rw [mix_eq, Nat.land_comm]
  have hb : ((x.lane.toBitVec * BitVec.ofNat 64 11400714819323198485).ushiftRight 32).toNat &&&
      (2 ^ e - 1) < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left (BitVec.isLt _)
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hn64]
  congr 1
  · show (2 ^ 64 - 1 % 2 ^ 64 + 2 ^ e) % 2 ^ 64 = 2 ^ e - 1
    omega

/-- **The tag byte** the code writes: the old byte with the model's tag bit set. -/
theorem tag_eval {env : Env} {e : Nat} {x : K} (hn : env.vars 21 = BitVec.ofNat 64 (2 ^ e))
    (hx : env.vars Reg64.rsi.idx = x.lane.toBitVec) (he : e < 64) (b : BitVec 64) :
    byteOf (BinOp.apply .or .W8 b (tagS.eval env)) 0 =
      UInt8.ofNat b.toNat ||| (home (2 ^ e) x).2 := by
  simp only [tagS, mixS, nS, xS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hn, hx]
  simp only [low8_replaceLow]
  have hlo : ∀ v : BitVec 8, low .W8 (ext .W8 v) = v := fun v ↦ by
    simp only [low, ext, Width.bits]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have h1 : low .W8 1#64 = 1#8 := rfl
  have h7 : low .W8 7#64 = 7#8 := rfl
  have h32 : shiftCount .W64 32#64 = 32 := rfl
  have hz : shiftCount .W64 (BitVec.ofNat 64 (2 ^ e)).ctz = e := by
    unfold shiftCount shiftMask low
    rw [BitVec.toNat_setWidth, twoPow_ctz he]
    show e % 2 ^ 8 &&& 63 = e
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) he
  simp only [hlo, h1, h7, h32, hz]
  set c := (BitVec.ushiftRight (11400714819323198485#64 * x.lane.toBitVec) 32).ushiftRight e
  have hsc : ∀ X : BitVec 64, shiftCount .W8 (X.replaceLow (low .W8 c &&& 7#8)) = c.toNat &&& 7 :=
    fun X ↦ by
      unfold shiftCount shiftMask
      rw [low8_replaceLow, BitVec.toNat_and]
      simp only [low, Width.bits, BitVec.toNat_setWidth]
      show c.toNat % 2 ^ 8 &&& 7 &&& 31 = c.toNat &&& 7
      rw [Nat.and_assoc, show (7 : Nat) &&& 31 = 7 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 3,
        Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.mod_mod_of_dvd _ (by decide)]
  rw [hsc, or_bit b (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]
  congr 2
  rw [mix_eq, Nat.log2_two_pow, BitVec.mul_comm, ← BitVec.toNat_ushiftRight]
  rfl

end

end ProverX64V3Clmul.Hints.Insert
