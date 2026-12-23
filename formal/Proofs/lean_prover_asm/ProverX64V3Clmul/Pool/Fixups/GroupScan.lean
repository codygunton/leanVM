module

public import ProverX64V3Clmul.Pool.Fixups.Mask
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel

/-!
# The scan of a hashbrown group's matching bytes, generic in the registers (x86-64)

rustc compiles each hashbrown probe's scan of a group the same way, up to registers: the mask `b`
of the group's matching bytes (`VPMOVMSKB`), its lowest set bit (`tzcnt`) added to the group's
position `p` and masked by the table's mask `m` (`bucketIdxOf p b m`), and the mask with its lowest
bit cleared (`lea -1(%b), %t; andw %b, %t`: `subOne b`, `andLowOf b`, `clrLowOf b`), whose 16 bits
`zBOf b` tests. Their values on numbers, for any registers:

- `ctz_spec`: `tzcnt` of a nonzero mask of 16 bits is its lowest set bit;
- `eval_bucketIdxOf`: the bucket of the lowest matching byte;
- `eval_subOne`, `eval_andLowOf`, `eval_zBOf`, `eval_clrLowOf`: `R - 1` and `R & (R - 1)`.

The probes' value modules (`Pool.Fixups.ProbeValues`, `SegWalk.GLog`) instantiate them.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `b - 1` on 32 bits (`lea -1(%b), %t`). -/
def subOne (b : Reg64) : Sym := .un .trunc .W32 (.bin .add .W64 (.reg b) (.lit 18446744073709551615))

/-- Its 16 bits `and` `b`'s (`andw %b, %t`). -/
def andLowOf (b : Reg64) : Sym := .bin .and .W16 (subOne b) (.reg b)

/-- The matching bytes left after the lowest, `b & (b - 1)` of 16 bits, nonzero. -/
def zBOf (b : Reg64) : SBool := (SBool.cmp .eq .W16 (andLowOf b) (.lit 0)).not

/-- `b` with its lowest set bit cleared, as `lea -1(%b), %t; andw %b, %t` leave `t`. -/
def clrLowOf (b : Reg64) : Sym := .un .trunc .W32 (.bin .merge .W16 (subOne b) (andLowOf b))

/-- The bucket of the lowest matching byte of the mask `b`, `(p + tzcnt b) & m`. -/
def bucketIdxOf (p b m : Reg64) : Sym :=
  .bin .and .W64 (.bin .add .W64 (.reg p) (.un .ctz .W32 (.reg b))) (.reg m)

end

public section

/-! ## Numbers -/

theorem uint8_beq_toNat (a b : UInt8) : decide (a.toNat = b.toNat) = (a == b) := by
  by_cases h : a = b
  · simp [h]
  · have : a.toNat ≠ b.toNat := fun he ↦ h (UInt8.toNat_inj.mp he)
    simp [h, this]

theorem toNat_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem low32_eq_zero {x : BitVec 64} (hx : x.toNat < 2 ^ 16) :
    (low .W32 x == 0) = decide (x.toNat = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low]
  simp only [Width.bits]
  rw [show (0 : BitVec 32).toNat = 0 from rfl]
  omega

theorem replaceLow_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 16) (y : BitVec 16) :
    (x.replaceLow y).toNat = y.toNat := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.toNat_setWidth]
  change ((BitVec.extractLsb' 16 (64 - 16) x) ++ y).toNat % 2 ^ 64 = y.toNat
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt hx, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (by decide))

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

/-! ## The terms -/

variable [Kraken.Labels] {env : Env}

/-- **The bucket of the lowest matching byte**: `(pos + tzcnt R) & mask`. -/
theorem eval_bucketIdxOf {p b m : Reg64} {pos R mask : Nat}
    (hp : env.regs p = BitVec.ofNat 64 pos) (hb : env.regs b = BitVec.ofNat 64 R)
    (hm : env.regs m = BitVec.ofNat 64 mask) (hmask : mask < 2 ^ 64) :
    (bucketIdxOf p b m).eval env =
      BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask) := by
  have hlow : low .W32 (BitVec.ofNat 64 R) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    simp only [BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [bucketIdxOf, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hp, hb, hm, hlow]
  apply BitVec.eq_of_toNat_eq
  have hc : (ext .W32 (BitVec.ofNat 32 R).ctz).toNat = (BitVec.ofNat 32 R).ctz.toNat :=
    toNat_ext _ _
  have hlt : (pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hmask
  simp only [BitVec.toNat_and, BitVec.toNat_add, hc, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hmask, Nat.mod_add_mod, and_mask_mod hmask]

/-- **`R - 1`** on 32 bits. -/
theorem eval_subOne {b : Reg64} {R : Nat} (hb : env.regs b = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : (subOne b).eval env = BitVec.ofNat 64 (R - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  -- `R - 1` as `R + (2 ^ 64 - 1)` in BitVec, not by `omega` on the literal (the kernel's check of
  -- that recurses too deep).
  have hadd : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 18446744073709551615 =
      BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add, BitVec.add_assoc,
      show 1#64 + BitVec.ofNat 64 18446744073709551615 = 0#64 from by decide, BitVec.add_zero]
  simp only [subOne, Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, hb, hadd,
    Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

/-- **`R & (R - 1)`** on 16 bits. -/
theorem eval_andLowOf {b : Reg64} {R : Nat} (hb : env.regs b = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : (andLowOf b).eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  rw [show (andLowOf b).eval env = BinOp.apply .and .W16 ((subOne b).eval env) (env.regs b)
      from rfl, eval_subOne hb h1 hR, hb]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat, Width.bits]
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [Nat.mod_eq_of_lt (show R < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show R - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show R - 1 < 2 ^ 16 by omega), Nat.mod_eq_of_lt hR, Nat.and_comm,
    Nat.mod_eq_of_lt (by omega)]

/-- **More matching bytes**: `R & (R - 1)` nonzero. -/
theorem eval_zBOf {b : Reg64} {R : Nat} (hb : env.regs b = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : (zBOf b).eval env = !decide (R &&& (R - 1) = 0) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show (zBOf b).eval env = !CmpOp.apply .eq .W16 ((andLowOf b).eval env) (BitVec.ofNat 64 0)
      from rfl, eval_andLowOf hb h1 hR]
  congr 1
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-- **The mask with its lowest bit cleared**: `R & (R - 1)`. -/
theorem eval_clrLowOf {b : Reg64} {R : Nat} (hb : env.regs b = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : (clrLowOf b).eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show (clrLowOf b).eval env = UnOp.apply .trunc .W32
      (BinOp.apply .merge .W16 ((subOne b).eval env) ((andLowOf b).eval env)) from rfl,
    eval_subOne hb h1 hR, eval_andLowOf hb h1 hR]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, toNat_ext, toNat_low]
  rw [replaceLow_toNat (by simp only [BitVec.toNat_ofNat]; omega), toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end

end ProverX64V3Clmul.Pool.Fixups
