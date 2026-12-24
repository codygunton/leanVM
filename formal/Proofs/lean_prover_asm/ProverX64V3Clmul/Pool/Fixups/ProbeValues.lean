module

public import ProverX64V3Clmul.Pool.Fixups.ExecProbe
public import ProverX64V3Clmul.Pool.Fixups.GroupScan
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel
public import ProverAsm.Runtime.FixupsTable

/-!
# The probe's symbolic values (x86-64)

The values of the probe's walks' symbolic terms (`ExecProbe`) on numbers: the group's mask of `h2`
bytes (`grpMask_testBit`), its test (`eval_zX`), the bucket's offset (`eval_bucketOff`), the key's
comparison (`eval_zK`), and the mask with its lowest bit cleared (`eval_zB`, `eval_clrLow`). The
scan's terms are `GroupScan`'s for R15, RDI and R10 (`ctz_spec`, `eval_bucketIdxOf`,
`eval_clrLowOf`).
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-- Byte `q` of a vector register. -/
def vbyte (z : BitVec 512) (q : Nat) : Nat := (lane64 z (q / 8)).toNat / 2 ^ (8 * (q % 8)) % 256

/-- XMM's 16 bytes are `h`. -/
def H2At (z : BitVec 512) (h : Nat) : Prop := ∀ q < 16, vbyte z q = h

end

public section

variable [Kraken.Labels] {env : Env}

/-! ## Bytes -/

theorem byteV_h2L {q : Nat} (hq : q < 16) : byteV env h2L q = vbyte (env.zmms .mm1) q := by
  have h8 : q / 8 < 8 := by omega
  simp [byteV, vbyte, h2L, mkLanes, vlaneAt, h8, Sym.eval]

theorem byteV_grpL {q : Nat} (hq : q < 16) :
    byteV env grpL q = ((env.mem0.get? (env.base 1 + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt grpL (q / 8) = .load 1 (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt, grpL]
  have hb := byteOf_load (env := env) (r := 1) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-- **The group's `h2` mask**: bit `j` is set exactly when `j < 16` and byte `j` of the group is
XMM1's. -/
theorem grpMask_testBit (j : Nat) :
    ((grpMask.eval env).toNat).testBit j =
      (decide (j < 16) && decide (byteV env grpL j = byteV env h2L j)) := by
  rw [← BitVec.getLsbD, grpMask, movmsk_cmpeq_getLsbD]

theorem grpMask_lt : (grpMask.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

/-! ## Comparisons on 32 bits of masks of 16 -/

theorem eval_zX : zX.eval env = decide ((grpMask.eval env).toNat = 0) := by
  have h := grpMask_lt (env := env)
  simp only [zX, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (grpMask.eval env))) = low .W32 (grpMask.eval env) by
    simp [low, ext], show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, low32_eq_zero h]

/-! ## The bucket -/

theorem eval_bucketIdx {pos R mask : Nat} (hrdi : env.regs .rdi = BitVec.ofNat 64 pos)
    (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (hr10 : env.regs .r10 = BitVec.ofNat 64 mask)
    (hm : mask < 2 ^ 64) :
    bucketIdx.eval env =
      BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask) :=
  eval_bucketIdxOf hrdi hr15 hr10 hm

omit [Kraken.Labels] in
theorem ofNat_mul48 (I : Nat) : BitVec.ofNat 64 (48 * I) = 48#64 * BitVec.ofNat 64 I := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
  omega

omit [Kraken.Labels] in
theorem neg48 (x : BitVec 64) : (-x + -x * BitVec.ofNat 64 2) <<< (4 : Nat) = 0 - 48#64 * x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_neg,
    BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show (0 : BitVec 64).toNat = 0 from rfl]
  have := x.isLt
  omega

theorem eval_bucketOff {I : Nat} (h : bucketIdx.eval env = BitVec.ofNat 64 I) :
    bucketOff.eval env = 0 - BitVec.ofNat 64 (48 * I) := by
  simp only [bucketOff, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, h]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, ofNat_mul48]
  exact neg48 _

omit [Kraken.Labels] in
/-- The bucket's key's region: `RBP + R11 - 48` is `bucketAt`. -/
theorem bucket_alias (ctrl : BitVec 64) (I : Nat) :
    ctrl + (0 - BitVec.ofNat 64 (48 * I)) =
      ProverAsm.Runtime.bucketAt ctrl I + BitVec.ofInt 64 48 := by
  simp only [ProverAsm.Runtime.bucketAt]
  rw [show 48 * (I + 1) = 48 * I + 48 by omega, BitVec.ofNat_add,
    show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl]
  generalize BitVec.ofNat 64 (48 * I) = x
  bv_omega

omit [Kraken.Labels] in
/-- The bucket's delta's region: `RBP + R11 - 4` is 44 past `bucketAt`. -/
theorem delta_alias (ctrl : BitVec 64) (I : Nat) :
    ctrl + (0 - BitVec.ofNat 64 (48 * I)) =
      ProverAsm.Runtime.bucketAt ctrl I + 44#64 + BitVec.ofInt 64 4 := by
  simp only [ProverAsm.Runtime.bucketAt]
  rw [show 48 * (I + 1) = 48 * I + 48 by omega, BitVec.ofNat_add,
    show BitVec.ofInt 64 4 = BitVec.ofNat 64 4 from rfl]
  generalize BitVec.ofNat 64 (48 * I) = x
  bv_omega

/-! ## The key -/

theorem eval_zK {key kI : Nat} (hrdx : env.regs .rdx = BitVec.ofNat 64 key) (hk : key < 2 ^ 32)
    (hl : env.load 1 0 4 = BitVec.ofNat 64 kI) (hkI : kI < 2 ^ 32) :
    zK.eval env = decide (key = kI) := by
  simp only [zK, SBool.eval, Sym.eval, CmpOp.apply, hrdx]
  rw [hl, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low,
    toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-! ## Clearing the lowest bit -/

theorem eval_r15m1 {R : Nat} (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : r15m1.eval env = BitVec.ofNat 64 (R - 1) :=
  eval_subOne hr15 h1 hR

theorem eval_andLow {R : Nat} (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : andLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) :=
  eval_andLowOf hr15 h1 hR

theorem eval_zB {R : Nat} (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : zB.eval env = !decide (R &&& (R - 1) = 0) :=
  eval_zBOf hr15 h1 hR

theorem eval_clrLow {R : Nat} (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : clrLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) :=
  eval_clrLowOf hr15 h1 hR

end

end ProverX64V3Clmul.Pool.Fixups
