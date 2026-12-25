module

public import ProverX64V3Clmul.Execute.Links.Checks
public import ProverX64V3Clmul.Pool.Fixups.FixValues
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel
public import ProverAsm.Model.HashTable.Insert
import ProverAsm.Heavy

/-!
# `link` (x86-64): the probe's and the slot search's values

The walks' terms (`Links.Checks`) on numbers: a group's masks of `h2` and `EMPTY` bytes and their
tests; the bucket's index and end; the key's comparison; the mask with its lowest bit cleared; the
mask of special bytes (`firstSpecial`); a control byte and its test. As `Mem::spread`'s
(`WalkMem.Callee.Spread.Values`), in the registers of `link`.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (WordAt)
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte H2At movmsk_cmpeq_getLsbD movmsk_cmpeq_lt
  low32_eq_zero replaceLow_toNat movmskB_getLsbD and_mask_mod)
open ProverAsm.Runtime.HashTable (ctrlEmpty)

@[expose] public section

/-- XMM's 16 bytes are the group's at `pos` of the control bytes `ctrl`. -/
def GrpIn (z : BitVec 512) (ctrl : Nat → UInt8) (pos : Nat) : Prop :=
  ∀ q < 16, vbyte z q = (ctrl (pos + q)).toNat

/-- The group at `pos` holds an `EMPTY` byte. -/
def HasEmpty (ctrl : Nat → UInt8) (pos : Nat) : Prop := ∃ j < 16, ctrl (pos + j) = ctrlEmpty

end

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

/-- XMM2 loaded with the group. -/
theorem vbyte_grpL {z : BitVec 512} (h : VecOk env grpL z) {q : Nat} (hq : q < 16) :
    vbyte z q = byteV env grpL q := by
  rw [vbyte, h (q / 8) (by omega)]
  rfl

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
      (decide (j < 16) && decide (byteV env grpL j = byteV env (xL .mm0) j)) := by
  rw [← BitVec.getLsbD, grpMask, movmsk_cmpeq_getLsbD]

theorem grpMask_lt : (grpMask.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
theorem emptyMask_lt : (emptyMask.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
theorem emptyMask2_lt : (emptyMask2.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

omit [Kraken.Labels] in
theorem uint8_toNat_ff {b : UInt8} : b.toNat = 0xFF ↔ b = ctrlEmpty := by
  constructor
  · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
  · rintro rfl; rfl

/-- **An `EMPTY` mask** of 16 bytes `byteV env a`, XMM1 all ones: zero exactly when no byte is
`EMPTY`. -/
theorem emptyMask_zero' {a : List Sym} {ctrl : Nat → UInt8} {pos : Nat}
    (hg : ∀ j < 16, byteV env a j = (ctrl (pos + j)).toNat) (h1 : H2At (env.zmms .mm1) 0xFF) :
    ((movmskB 16 (cmpeqBLanes 2 a (xL .mm1))).eval env).toNat = 0 ↔ ¬ HasEmpty ctrl pos := by
  have hbits : ∀ j, ((movmskB 16 (cmpeqBLanes 2 a (xL .mm1))).eval env).toNat.testBit j =
      (decide (j < 16) && decide ((ctrl (pos + j)).toNat = 0xFF)) := by
    intro j
    rw [← BitVec.getLsbD, movmsk_cmpeq_getLsbD]
    by_cases hj : j < 16
    · rw [hg j hj, byteV_xL _ hj, h1 j hj]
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

/-- The group's `EMPTY` mask's test. -/
theorem eval_empty {ctrl : Nat → UInt8} {pos : Nat} {b : Bool}
    (hg : ∀ j < 16, byteV env grpL j = (ctrl (pos + j)).toNat) (h1 : H2At (env.zmms .mm1) 0xFF)
    (h : (zeroOf emptyMask).not.eval env = b) : b = true ↔ HasEmpty ctrl pos := by
  have := emptyMask_zero' hg h1
  rw [← h, show (zeroOf emptyMask).not.eval env = !(zeroOf emptyMask).eval env from rfl,
    eval_zeroOf emptyMask_lt]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact (not_congr this).trans not_not

/-- XMM2's `EMPTY` mask's test. -/
theorem eval_empty2 {ctrl : Nat → UInt8} {pos : Nat} {b : Bool}
    (hg : GrpIn (env.zmms .mm2) ctrl pos) (h1 : H2At (env.zmms .mm1) 0xFF)
    (h : (zeroOf emptyMask2).not.eval env = b) : b = true ↔ HasEmpty ctrl pos := by
  have := emptyMask_zero' (fun j hj ↦ (byteV_xL .mm2 hj).trans (hg j hj)) h1
  rw [← h, show (zeroOf emptyMask2).not.eval env = !(zeroOf emptyMask2).eval env from rfl,
    eval_zeroOf emptyMask2_lt]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact (not_congr this).trans not_not

/-! ## The bucket -/

omit [Kraken.Labels] in
theorem toNat_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The bucket of the lowest bit of a mask, the group at `pos`. -/
theorem eval_ctzIdx {pos R mask : Nat} {P M : Sym} (hP : P.eval env = BitVec.ofNat 64 pos)
    (hM : M.eval env = BitVec.ofNat 64 R) (hrcx : env.regs .rcx = BitVec.ofNat 64 mask)
    (hm : mask < 2 ^ 64) :
    (ctzIdx P M).eval env = BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask) := by
  have hlow : low .W32 (BitVec.ofNat 64 R) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    simp only [BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [ctzIdx, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hP, hM, hrcx, hlow]
  apply BitVec.eq_of_toNat_eq
  have hc : (ext .W32 (BitVec.ofNat 32 R).ctz).toNat = (BitVec.ofNat 32 R).ctz.toNat :=
    toNat_ext _ _
  have hlt : (pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hm
  simp only [BitVec.toNat_and, BitVec.toNat_add, hc, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm, Nat.mod_add_mod, and_mask_mod hm]

omit [Kraken.Labels] in
/-- `32 n` (`shlq $5`). -/
theorem eval_shl5 (n : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits, Nat.shiftLeft_eq,
    Nat.mod_mul_mod]
  rw [Nat.mul_comm]

/-- The bucket's end, `ctrl - 32 I`. -/
theorem eval_ctzEnd {ctrl : BitVec 64} {I : Nat} {P M : Sym} (hrax : env.regs .rax = ctrl)
    (h : (ctzIdx P M).eval env = BitVec.ofNat 64 I) :
    (ctzEnd P M).eval env = ctrl - BitVec.ofNat 64 (32 * I) := by
  show BinOp.apply .sub .W64 (env.regs .rax) (BinOp.apply .shl .W64 ((ctzIdx P M).eval env)
    (BitVec.ofNat 64 5)) = _
  rw [h, eval_shl5, hrax]
  simp only [BinOp.apply, low_W64, ext_W64]

/-! ## The key -/

theorem eval_zK {L : Lay} {key kI : Nat} (hk : (env.regs L.kR).toNat % 2 ^ 32 = key)
    (hl : env.load 2 0 4 = BitVec.ofNat 64 kI) (hkI : kI < 2 ^ 32) :
    L.zK.eval env = decide (kI = key) := by
  simp only [Lay.zK, SBool.eval, Sym.eval, CmpOp.apply]
  rw [hl, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low,
    toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-! ## Clearing the lowest bit -/

theorem eval_rdim1 {R : Nat} (hr : env.regs .rdi = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : rdim1.eval env = BitVec.ofNat 64 (R - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  have hadd : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 18446744073709551615 =
      BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add, BitVec.add_assoc,
      show 1#64 + BitVec.ofNat 64 18446744073709551615 = 0#64 from by decide, BitVec.add_zero]
  simp only [rdim1, Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, hr, hadd,
    Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

theorem eval_andLow {R : Nat} (hr : env.regs .rdi = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : andLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  rw [show andLow.eval env = BinOp.apply .and .W16 (rdim1.eval env) (env.regs .rdi) from rfl,
    eval_rdim1 hr h1 hR, hr]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat, Width.bits]
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [Nat.mod_eq_of_lt (show R < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show R - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show R - 1 < 2 ^ 16 by omega), Nat.mod_eq_of_lt hR, Nat.and_comm,
    Nat.mod_eq_of_lt (by omega)]

theorem eval_zB {R : Nat} (hr : env.regs .rdi = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : zB.eval env = !decide (R &&& (R - 1) = 0) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show zB.eval env = !CmpOp.apply .eq .W16 (andLow.eval env) (BitVec.ofNat 64 0) from rfl,
    eval_andLow hr h1 hR]
  congr 1
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

theorem eval_clrLow {R : Nat} (hr : env.regs .rdi = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : clrLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show clrLow.eval env = UnOp.apply .trunc .W32
      (BinOp.apply .merge .W16 (rdim1.eval env) (andLow.eval env)) from rfl,
    eval_rdim1 hr h1 hR, eval_andLow hr h1 hR]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, toNat_ext, toNat_low]
  rw [replaceLow_toNat (by simp only [BitVec.toNat_ofNat]; omega), toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-! ## The slot's search -/

/-- **The group's special mask**: bit `j` set exactly when `j < 16` and byte `j`'s top bit is. -/
theorem topMask_testBit (j : Nat) :
    ((topMask.eval env).toNat).testBit j = (decide (j < 16) && decide (0x80 ≤ byteV env grpL j)) := by
  rw [← BitVec.getLsbD, topMask, movmskB_getLsbD (by decide)]
  congr 1
  have := Nat.mod_lt (((vlaneAt grpL (j / 8)).eval env).toNat / 2 ^ (8 * (j % 8)))
    (show 0 < 256 by decide)
  rw [show byteV env grpL j =
    ((vlaneAt grpL (j / 8)).eval env).toNat / 2 ^ (8 * (j % 8)) % 256 from rfl]
  generalize ((vlaneAt grpL (j / 8)).eval env).toNat / 2 ^ (8 * (j % 8)) % 256 = x at this ⊢
  rcases Nat.lt_or_ge x 0x80 with h | h
  · rw [Nat.testBit_lt_two_pow (by omega : x < 2 ^ 7)]; simp [h]
  · have : x.testBit 7 = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : x / 2 ^ 7 = 1 := by omega
      rw [this]; rfl
    simp [this, h]

theorem topMask_lt : (topMask.eval env).toNat < 2 ^ 16 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [topMask_testBit]
  simp [show ¬ j < 16 by omega]

omit [Kraken.Labels] in
/-- The lowest set bit of a mask of the group's special bytes is `firstSpecial`'s. -/
theorem firstSpecial_of_bits {K V : Type} {t : ProverAsm.Runtime.HashTable.RawTable K V}
    {pos R : Nat}
    (hR : ∀ j, R.testBit j = (decide (j < 16) && decide (0x80 ≤ (t.ctrl (pos + j)).toNat)))
    {b : Nat} (hb : R.testBit b = true) (hlow : ∀ j < b, R.testBit j = false) :
    t.firstSpecial pos = some b := by
  rw [hR] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  unfold ProverAsm.Runtime.HashTable.RawTable.firstSpecial
  exact ProverX64V3Clmul.Pool.Fixups.find?_range_of_first 16 b hb.1 (by simpa using hb.2)
    fun j hj ↦ by
      have := hlow j hj
      rw [hR] at this
      simpa [show j < 16 by omega] using this

omit [Kraken.Labels] in
/-- A mask of no special byte: `firstSpecial` finds none. -/
theorem firstSpecial_of_zero {K V : Type} {t : ProverAsm.Runtime.HashTable.RawTable K V}
    {pos : Nat} (hR : ∀ j, (0 : Nat).testBit j =
      (decide (j < 16) && decide (0x80 ≤ (t.ctrl (pos + j)).toNat))) :
    t.firstSpecial pos = none := by
  unfold ProverAsm.Runtime.HashTable.RawTable.firstSpecial
  refine List.find?_eq_none.2 fun j hj ↦ ?_
  have := hR j
  simp only [Nat.zero_testBit, List.mem_range.1 hj, decide_true, Bool.true_and] at this
  have h2 : ¬ 0x80 ≤ (t.ctrl (pos + j)).toNat := by simpa using this.symm
  simpa using h2

omit [Kraken.Labels] in
/-- A byte zero-extended is itself. -/
theorem zext8_ofNat {b : Nat} (hb : b < 256) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
  have key : ∀ b < 256, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
    decide +kernel
  exact key b hb

theorem eval_ctrlByte {b : Nat} (hb : b < 256) (h : env.load 2 0 1 = BitVec.ofNat 64 b) :
    ctrlByte.eval env = BitVec.ofNat 64 b := by
  show UnOp.apply (.zext .W8) .W32 (env.load 2 0 1) = _
  rw [h, zext8_ofNat hb]

/-- The control byte's test: full exactly when below `0x80`. -/
theorem eval_zFull {b : Nat} (hb : b < 256) (h : env.load 2 0 1 = BitVec.ofNat 64 b) :
    zFull.eval env = decide (b < 0x80) := by
  have key : ∀ b < 256, (!(low .W8 (BinOp.apply .and .W8
      (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b))
      (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b)))).msb) = decide (b < 0x80) := by
    decide +kernel
  rw [← key b hb]
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 0 1))
    (UnOp.apply (.zext .W8) .W32 (env.load 2 0 1)))).msb) = _
  rw [h]

/-- The low bit of an `EMPTY` or `DELETED` byte. -/
theorem eval_lowBit {b : UInt8} (hr : env.regs .rsi = BitVec.ofNat 64 b.toNat)
    (hb : b = ctrlEmpty ∨ b = ProverAsm.Runtime.HashTable.ctrlDeleted) :
    lowBit.eval env = if b = ctrlEmpty then 1#64 else 0#64 := by
  show UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (env.regs .rsi)
    (BinOp.apply .and .W8 (env.regs .rsi) (BitVec.ofNat 64 1))) = _
  rw [hr]
  rcases hb with rfl | rfl <;> decide +kernel

end

end ProverX64V3Clmul.Execute.Links
