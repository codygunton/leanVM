module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.WalkProbe
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues

/-!
# `Segment::over` (x86-64): the overlay probe's symbolic values

The values of the probe's walks' terms (`Over.WalkProbe`) on numbers, as `Pool.Fixups.ProbeValues`
gives them for `finish`'s copy of the probe: the group's masks of `h2` and `EMPTY` bytes
(`grpMask_testBit`, `emptyMask_testBit`, `emptyMask1_testBit`) and their tests, the bucket's offset
(`eval_bucketOff`), the key's comparison (`eval_zK`), the mask with its lowest bit cleared
(`eval_zB`, `eval_clrLow`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte H2At movmsk_cmpeq_getLsbD movmsk_cmpeq_lt low32_eq_zero
  ofNat_mul48 neg48 replaceLow_toNat)

public section

variable [Kraken.Labels] {env : Env}

/-! ## Bytes -/

theorem byteV_xL (r : RegMm) {q : Nat} (hq : q < 16) : byteV env (xL r) q = vbyte (env.zmms r) q := by
  have h8 : q / 8 < 8 := by omega
  simp [byteV, vbyte, xL, mkLanes, vlaneAt, h8, Sym.eval]

theorem byteV_grpL {q : Nat} (hq : q < 16) :
    byteV env grpL q = ((env.mem0.get? (env.base 2 + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt grpL (q / 8) = .load 2 (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt, grpL]
  have hb := byteOf_load (env := env) (r := 2) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-- **The group's `h2` mask**: bit `j` set exactly when `j < 16` and byte `j` of the group is
XMM3's. -/
theorem grpMask_testBit (j : Nat) :
    ((grpMask.eval env).toNat).testBit j =
      (decide (j < 16) && decide (byteV env grpL j = byteV env (xL .mm3) j)) := by
  rw [← BitVec.getLsbD, grpMask, movmsk_cmpeq_getLsbD]

theorem grpMask_lt : (grpMask.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

/-- **The group's `EMPTY` mask**: bit `j` set exactly when `j < 16` and byte `j` of the group is
XMM0's. -/
theorem emptyMask_testBit (j : Nat) :
    ((emptyMask.eval env).toNat).testBit j =
      (decide (j < 16) && decide (byteV env grpL j = byteV env (xL .mm0) j)) := by
  rw [← BitVec.getLsbD, emptyMask, movmsk_cmpeq_getLsbD]

theorem emptyMask_lt : (emptyMask.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

/-- **XMM1's `EMPTY` mask.** -/
theorem emptyMask1_testBit (j : Nat) :
    ((emptyMask1.eval env).toNat).testBit j =
      (decide (j < 16) && decide (byteV env (xL .mm1) j = byteV env (xL .mm0) j)) := by
  rw [← BitVec.getLsbD, emptyMask1, movmsk_cmpeq_getLsbD]

theorem emptyMask1_lt : (emptyMask1.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

/-- A test of a 16-bit mask against itself on 32 bits. -/
theorem eval_maskZero {M : Sym} (h : (M.eval env).toNat < 2 ^ 16) :
    (SBool.cmp .eq .W32 (.bin .and .W32 M M) (.lit 0)).eval env = decide ((M.eval env).toNat = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (M.eval env))) = low .W32 (M.eval env) by
    simp [low, ext], show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, low32_eq_zero h]

theorem eval_zX : zX.eval env = decide ((grpMask.eval env).toNat = 0) := eval_maskZero grpMask_lt

theorem eval_zE : zE.eval env = decide ((emptyMask.eval env).toNat = 0) :=
  eval_maskZero emptyMask_lt

theorem eval_zE1 : zE1.eval env = decide ((emptyMask1.eval env).toNat = 0) :=
  eval_maskZero emptyMask1_lt

omit [Kraken.Labels] in
/-- A mask whose bits are the bytes `P j` of 16 is zero exactly when no byte holds. -/
theorem mask_zero_iff {R : Nat} {P : Nat → Bool} (hR : ∀ j, R.testBit j = (decide (j < 16) && P j)) :
    R = 0 ↔ ∀ j < 16, P j = false := by
  constructor
  · rintro rfl j hj
    have := hR j
    simp only [Nat.zero_testBit, hj, decide_true, Bool.true_and] at this
    exact this.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [hR, Nat.zero_testBit]
    by_cases hj : j < 16
    · simp [hj, h j hj]
    · simp [hj]

/-! ## The bucket -/

theorem eval_bucketIdx {pos R mask : Nat} (hr8 : env.regs .r8 = BitVec.ofNat 64 pos)
    (hr9 : env.regs .r9 = BitVec.ofNat 64 R) (hrcx : env.regs .rcx = BitVec.ofNat 64 mask)
    (hm : mask < 2 ^ 64) :
    bucketIdx.eval env =
      BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask) := by
  have hlow : low .W32 (BitVec.ofNat 64 R) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    simp only [BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [bucketIdx, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hr8, hr9, hrcx,
    hlow]
  apply BitVec.eq_of_toNat_eq
  have hc : (ext .W32 (BitVec.ofNat 32 R).ctz).toNat = (BitVec.ofNat 32 R).ctz.toNat :=
    toNat_ext _ _
  have hlt : (pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hm
  simp only [BitVec.toNat_and, BitVec.toNat_add, hc, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm, Nat.mod_add_mod,
    ProverX64V3Clmul.Pool.Fixups.and_mask_mod hm]

theorem eval_bucketOff {I : Nat} (h : bucketIdx.eval env = BitVec.ofNat 64 I) :
    bucketOff.eval env = 0 - BitVec.ofNat 64 (48 * I) := by
  simp only [bucketOff, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, h]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, ofNat_mul48]
  exact neg48 _

/-! ## The key -/

theorem eval_zK {key kI : Nat} (hrsi : (env.regs .rsi).toNat % 2 ^ 32 = key)
    (hl : env.load 2 0 4 = BitVec.ofNat 64 kI) (hkI : kI < 2 ^ 32) :
    zK.eval env = decide (key = kI) := by
  simp only [zK, SBool.eval, Sym.eval, CmpOp.apply]
  rw [hl, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low,
    toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-! ## Clearing the lowest bit -/

theorem eval_r9m1 {R : Nat} (hr9 : env.regs .r9 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : r9m1.eval env = BitVec.ofNat 64 (R - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  have hadd : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 18446744073709551615 =
      BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add, BitVec.add_assoc,
      show 1#64 + BitVec.ofNat 64 18446744073709551615 = 0#64 from by decide, BitVec.add_zero]
  simp only [r9m1, Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, hr9, hadd,
    Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

theorem eval_andLow {R : Nat} (hr9 : env.regs .r9 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : andLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  rw [show andLow.eval env = BinOp.apply .and .W16 (r9m1.eval env) (env.regs .r9) from rfl,
    eval_r9m1 hr9 h1 hR, hr9]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat, Width.bits]
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [Nat.mod_eq_of_lt (show R < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show R - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show R - 1 < 2 ^ 16 by omega), Nat.mod_eq_of_lt hR, Nat.and_comm,
    Nat.mod_eq_of_lt (by omega)]

theorem eval_zB {R : Nat} (hr9 : env.regs .r9 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : zB.eval env = !decide (R &&& (R - 1) = 0) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show zB.eval env = !CmpOp.apply .eq .W16 (andLow.eval env) (BitVec.ofNat 64 0) from rfl,
    eval_andLow hr9 h1 hR]
  congr 1
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

theorem eval_clrLow {R : Nat} (hr9 : env.regs .r9 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : clrLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show clrLow.eval env = UnOp.apply .trunc .W32
      (BinOp.apply .merge .W16 (r9m1.eval env) (andLow.eval env)) from rfl,
    eval_r9m1 hr9 h1 hR, eval_andLow hr9 h1 hR]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, toNat_ext, toNat_low]
  rw [replaceLow_toNat (by simp only [BitVec.toNat_ofNat]; omega), toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
