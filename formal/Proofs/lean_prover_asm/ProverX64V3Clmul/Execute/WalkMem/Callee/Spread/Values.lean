module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public import ProverX64V3Clmul.Pool.Fixups.FixValues

/-!
# `Mem::spread` (x86-64): the probe's and the erase's symbolic values

The values of the walks' terms (`Spread.States`) on numbers: the cell's hash (`eval_hashS`) and its
`h2` in XMM0 (`h2At_of_h2L`); a group's masks of `h2` and `EMPTY` bytes (`grpMask_testBit`,
`emptyMask_zero`, `emptyMask1_zero`) and their tests; the bucket's index and end
(`eval_bucketIdx`, `eval_bucketEnd`); the key's comparison (`eval_zK`); the mask with its lowest
bit cleared (`eval_zB`, `eval_clrLow`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Segments (RawTable foldHash h2 ctrlEmpty)
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte H2At movmsk_cmpeq_getLsbD movmsk_cmpeq_lt
  low32_eq_zero replaceLow_toNat foldC foldHash_lo_hi hi_lt h2_eq toNat_ushiftRight' rep8bv_byte)

@[expose] public section

/-- XMM's 16 bytes are the group's at `pos`. -/
def GrpIn {V : Type} (z : BitVec 512) (t : RawTable V) (pos : Nat) : Prop :=
  ∀ q < 16, vbyte z q = (t.ctrl (pos + q)).toNat

/-- The group at `pos` holds an `EMPTY` byte. -/
def HasEmpty {V : Type} (t : RawTable V) (pos : Nat) : Prop := ∃ j < 16, t.ctrl (pos + j) = ctrlEmpty

end

public section

/-! ## The hash -/

variable [Kraken.Labels] {env : Env}

theorem kLit_eval : kLit.eval env = foldC := rfl

/-- **The cell's hash**: `Fold`'s `foldHash`. -/
theorem eval_hashS {x : Nat} (hk : env.load 3 0 4 = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    hashS.eval env = BitVec.ofNat 64 (foldHash x) := by
  have hxl : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have hh := hi_lt hx
  have hmh : BitVec.ofInt 64 ((foldC.unsigned * (BitVec.ofNat 64 x).unsigned) >>> (64 : Nat)) =
      BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) := by
    simp only [BitVec.unsigned, BitVec.toNat_ofNat, hxl]
    rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.ofInt_natCast]
  simp only [hashS, keyS, Sym.eval, kLit_eval, hk]
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits]
  rw [hmh, foldHash_lo_hi hx]
  apply BitVec.eq_of_toNat_eq
  have hlt : foldC.toNat * x % 2 ^ 64 ^^^ foldC.toNat * x / 2 ^ 64 < 2 ^ 64 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  simp only [BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, hxl]
  rw [Nat.mod_eq_of_lt (show foldC.toNat * x / 2 ^ 64 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt,
    Nat.xor_comm]

/-- **XMM0's bytes are the cell's `h2`.** -/
theorem h2At_of_h2L {x : Nat} (hk : env.load 3 0 4 = BitVec.ofNat 64 x) (hx : x < 2 ^ 32)
    {z : BitVec 512} (hv : VecOk env h2L z) : H2At z (h2 (foldHash x)).toNat := by
  intro q hq
  rw [vbyte, hv (q / 8) (by omega)]
  have hl : vlaneAt h2L (q / 8) = rep8 (mkUn .trunc .W8 (.un .trunc .W32 h2S)) := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, h2L, mkLanes, h]
  rw [hl, eval_rep8, rep8bv_byte _ (Nat.mod_lt _ (by decide)), h2_eq hx, toNat_low]
  simp only [h2S, keyS, Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, kLit_eval, hk,
    toNat_ext, toNat_low, Width.bits]
  rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl, toNat_ushiftRight',
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow]
  have : foldC.toNat * x % 2 ^ 64 / 2 ^ 57 < 2 ^ 7 :=
    Nat.div_lt_of_lt_mul (by
      have := Nat.mod_lt (foldC.toNat * x) (show 0 < 2 ^ 64 by decide); omega)
  omega

/-! ## Bytes -/

theorem byteV_xL (r : RegMm) {q : Nat} (hq : q < 16) : byteV env (xL r) q = vbyte (env.zmms r) q := by
  have h8 : q / 8 < 8 := by omega
  simp [byteV, vbyte, xL, mkLanes, vlaneAt, h8, Sym.eval]

theorem byteV_onesL {q : Nat} (hq : q < 16) : byteV env onesL q = 0xFF := by
  have h8 : q / 8 < 2 := by omega
  have hl : vlaneAt onesL (q / 8) = .lit 18446744073709551615 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, onesL, mkLanes, h]
  simp only [byteV, hl, Sym.eval, BitVec.toNat_ofNat]
  have hq8 : q % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases (q % 8) <;> decide

theorem byteV_grpL (r : Nat) {q : Nat} (hq : q < 16) :
    byteV env (grpL r) q = ((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt (grpL r) (q / 8) = .load r (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt, grpL]
  have hb := byteOf_load (env := env) (r := r) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-! ## Masks -/

/-- A test of a 16-bit mask against itself on 32 bits. -/
theorem eval_zeroOf {M : Sym} (h : (M.eval env).toNat < 2 ^ 16) :
    (zeroOf M).eval env = decide ((M.eval env).toNat = 0) := by
  simp only [zeroOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (M.eval env))) = low .W32 (M.eval env) by
    simp [low, ext], show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, low32_eq_zero h]

omit [Kraken.Labels] in
/-- A mask whose bits are the bytes `P j` of 16 is zero exactly when no byte holds. -/
theorem mask_zero_iff {R : Nat} {P : Nat → Bool}
    (hR : ∀ j, R.testBit j = (decide (j < 16) && P j)) : R = 0 ↔ ∀ j < 16, P j = false := by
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

/-- **The group's `h2` mask**: bit `j` set exactly when `j < 16` and byte `j` of the group is
XMM0's. -/
theorem grpMask_testBit (j : Nat) :
    ((grpMask.eval env).toNat).testBit j =
      (decide (j < 16) && decide (byteV env (grpL 3) j = byteV env (xL .mm0) j)) := by
  rw [← BitVec.getLsbD, grpMask, movmsk_cmpeq_getLsbD]

theorem grpMask_lt : (grpMask.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

theorem eval_zX : zX.eval env = decide ((grpMask.eval env).toNat = 0) := eval_zeroOf grpMask_lt

omit [Kraken.Labels] in
theorem uint8_toNat_ff {b : UInt8} : b.toNat = 0xFF ↔ b = ctrlEmpty := by
  constructor
  · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
  · rintro rfl; rfl

/-- **An `EMPTY` mask** of 16 bytes `byteV env a`: zero exactly when no byte is `EMPTY`. -/
theorem emptyMask_zero' {a : List Sym} {V : Type} {t : RawTable V} {pos : Nat}
    (hg : ∀ j < 16, byteV env a j = (t.ctrl (pos + j)).toNat) (swap : Bool) :
    ((movmskB 16 (if swap then cmpeqBLanes 2 onesL a else cmpeqBLanes 2 a onesL)).eval
      env).toNat = 0 ↔ ¬ HasEmpty t pos := by
  have hbits : ∀ j, ((movmskB 16 (if swap then cmpeqBLanes 2 onesL a else cmpeqBLanes 2 a onesL)).eval
      env).toNat.testBit j = (decide (j < 16) && decide ((t.ctrl (pos + j)).toNat = 0xFF)) := by
    intro j
    rw [← BitVec.getLsbD]
    cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [movmsk_cmpeq_getLsbD] <;>
      by_cases hj : j < 16
    · rw [hg j hj, byteV_onesL hj]
    · simp [hj]
    · rw [hg j hj, byteV_onesL hj]
      simp only [hj, decide_true, Bool.true_and, eq_comm]
    · simp [hj]
  rw [mask_zero_iff hbits]
  unfold HasEmpty
  constructor
  · rintro h ⟨j, hj, he⟩
    have := h j hj
    rw [he] at this
    exact absurd this (by decide)
  · intro h j hj
    rw [decide_eq_false_iff_not, uint8_toNat_ff]
    exact fun he ↦ h ⟨j, hj, he⟩

theorem emptyMask_lt : (emptyMask.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
theorem emptyMask1_lt : (emptyMask1.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

/-- The group's `EMPTY` mask is zero exactly when the group holds no `EMPTY` byte. -/
theorem emptyMask_zero {V : Type} {t : RawTable V} {pos : Nat}
    (hg : ∀ j < 16, byteV env (grpL 3) j = (t.ctrl (pos + j)).toNat) :
    (emptyMask.eval env).toNat = 0 ↔ ¬ HasEmpty t pos :=
  emptyMask_zero' hg false

/-- XMM1's `EMPTY` mask is zero exactly when the group in it holds no `EMPTY` byte. -/
theorem emptyMask1_zero {V : Type} {t : RawTable V} {pos : Nat}
    (hg : GrpIn (env.zmms .mm1) t pos) : (emptyMask1.eval env).toNat = 0 ↔ ¬ HasEmpty t pos :=
  emptyMask_zero' (fun j hj ↦ (byteV_xL .mm1 hj).trans (hg j hj)) false

/-! ## The bucket -/

omit [Kraken.Labels] in
theorem toNat_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem eval_bucketIdx {pos R mask : Nat} (hrcx : env.regs .rcx = BitVec.ofNat 64 pos)
    (hr10 : env.regs .r10 = BitVec.ofNat 64 R) (hrsi : env.regs .rsi = BitVec.ofNat 64 mask)
    (hm : mask < 2 ^ 64) :
    bucketIdx.eval env = BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask) := by
  have hlow : low .W32 (BitVec.ofNat 64 R) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    simp only [BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [bucketIdx, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hrcx, hr10, hrsi,
    hlow]
  apply BitVec.eq_of_toNat_eq
  have hc : (ext .W32 (BitVec.ofNat 32 R).ctz).toNat = (BitVec.ofNat 32 R).ctz.toNat :=
    toNat_ext _ _
  have hlt : (pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hm
  simp only [BitVec.toNat_and, BitVec.toNat_add, hc, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm, Nat.mod_add_mod,
    ProverX64V3Clmul.Pool.Fixups.and_mask_mod hm]

/-- The bucket's end, `ctrl - 32 I`. -/
theorem eval_bucketEnd {ctrl : BitVec 64} {I : Nat} (hrbx : env.regs .rbx = ctrl)
    (h : bucketIdx.eval env = BitVec.ofNat 64 I) :
    bucketEnd.eval env = ctrl - BitVec.ofNat 64 (32 * I) := by
  simp only [bucketEnd, Sym.eval, BinOp.apply, low_W64, ext_W64, h, hrbx]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits, Nat.shiftLeft_eq,
    Nat.mod_mul_mod]
  rw [Nat.mul_comm]

/-! ## The key -/

theorem eval_zK {key kI : Nat} (hrdx : (env.regs .rdx).toNat % 2 ^ 32 = key)
    (hl : env.load 3 0 4 = BitVec.ofNat 64 kI) (hkI : kI < 2 ^ 32) :
    zK.eval env = decide (key = kI) := by
  simp only [zK, SBool.eval, Sym.eval, CmpOp.apply]
  rw [hl, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low,
    toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-! ## Clearing the lowest bit -/

theorem eval_r10m1 {R : Nat} (hr10 : env.regs .r10 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : r10m1.eval env = BitVec.ofNat 64 (R - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  have hadd : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 18446744073709551615 =
      BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add, BitVec.add_assoc,
      show 1#64 + BitVec.ofNat 64 18446744073709551615 = 0#64 from by decide, BitVec.add_zero]
  simp only [r10m1, Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, hr10, hadd,
    Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

theorem eval_andLow {R : Nat} (hr10 : env.regs .r10 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : andLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  rw [show andLow.eval env = BinOp.apply .and .W16 (r10m1.eval env) (env.regs .r10) from rfl,
    eval_r10m1 hr10 h1 hR, hr10]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat, Width.bits]
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [Nat.mod_eq_of_lt (show R < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show R - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show R - 1 < 2 ^ 16 by omega), Nat.mod_eq_of_lt hR, Nat.and_comm,
    Nat.mod_eq_of_lt (by omega)]

theorem eval_zB {R : Nat} (hr10 : env.regs .r10 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : zB.eval env = !decide (R &&& (R - 1) = 0) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show zB.eval env = !CmpOp.apply .eq .W16 (andLow.eval env) (BitVec.ofNat 64 0) from rfl,
    eval_andLow hr10 h1 hR]
  congr 1
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

theorem eval_clrLow {R : Nat} (hr10 : env.regs .r10 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : clrLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show clrLow.eval env = UnOp.apply .trunc .W32
      (BinOp.apply .merge .W16 (r10m1.eval env) (andLow.eval env)) from rfl,
    eval_r10m1 hr10 h1 hR, eval_andLow hr10 h1 hR]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, toNat_ext, toNat_low]
  rw [replaceLow_toNat (by simp only [BitVec.toNat_ofNat]; omega), toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
