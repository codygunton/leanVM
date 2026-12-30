module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the code's arithmetic

The cell `k = fp + offset` as the code adds it (`kSum`, `kSym`), its stride `k / 64` (`kHi`) and
first power `k % 64` (`kLo`), and the two tests: `k < MAX_CELLS` (`2 ^ 28`) and the table's cover
test `k / 64 < strides.len()`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `fp + offset`, 64 bits. -/
def kSum : Sym := .bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33))

/-- The stride's address, `strides + 8 (k / 64)`. -/
def strideSym : Sym := .bin .add .W64 (.var 35) (.bin .mul .W64 kHi (.lit 8))

/-- The first power's address, `g + 136 + 8 (k % 64)`. -/
def firstSym : Sym :=
  .bin .add .W64 (.bin .add .W64 (.ptr 3 0) (.bin .mul .W64 kLo (.lit 8))) (.lit 136)

end

public section

theorem covAliases_eq : covAliases = [(strideSym, 5, 0), (firstSym, 6, 0)] := rfl

theorem σCov_eq : σCov = [(24, strideSym), (25, firstSym)] := rfl

variable [Kraken.Labels] {env : Env} {fp o : Nat}

omit [Kraken.Labels] in
theorem toNat_ofNat_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **`fp + offset`**, both `u32`s. -/
theorem kSum_eval (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 o)
    (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32) : kSum.eval env = BitVec.ofNat 64 (fp + o) := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 o) 0 4 = BitVec.ofNat 64 o := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show o < 2 ^ (8 * 4) by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [kSum, Sym.eval, BinOp.apply, UnOp.apply, low, ext, h30, h33, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, hb]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- `k`, truncated to 32 bits. -/
theorem kSym_eval (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 o)
    (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32) :
    kSym.eval env = BitVec.ofNat 64 ((fp + o) % 2 ^ 32) := by
  have h := kSum_eval h30 h33 hfp ho
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (kSum.eval env)).toNat = _
  rw [h]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  have hk := Nat.mod_lt (fp + o) (show 0 < 2 ^ 32 by decide)
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- `k / 64`. -/
theorem kHi_eval (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 o)
    (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32) :
    kHi.eval env = BitVec.ofNat 64 ((fp + o) % 2 ^ 32 / 64) := by
  have h := kSym_eval h30 h33 hfp ho
  have hk := Nat.mod_lt (fp + o) (show 0 < 2 ^ 32 by decide)
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 (kSym.eval env) (BitVec.ofNat 64 6)).toNat = _
  rw [h]
  have h6 : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := rfl
  simp only [BinOp.apply, h6, low, ext, Width.bits, BitVec.toNat_setWidth]
  rw [toNat_ofNat_lt (by omega)]
  have hu : ∀ x : BitVec 32, (x.ushiftRight 6).toNat = x.toNat / 64 := fun x ↦ by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hu, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt (by omega)

omit [Kraken.Labels] in
/-- An unsigned 64-bit comparison of two numbers. -/
theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, toNat_ofNat_lt ha,
    toNat_ofNat_lt hb]

/-- **The test `k < MAX_CELLS`.** -/
theorem kLt_eval (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 o)
    (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32) :
    (SBool.cmp .ult .W64 kSum (.lit 268435456)).eval env = decide (fp + o < 268435456) := by
  show CmpOp.apply .ult .W64 (kSum.eval env) (BitVec.ofNat 64 268435456) = _
  rw [kSum_eval h30 h33 hfp ho, ult_ofNat (by omega) (by decide)]

/-- `k % 64`. -/
theorem kLo_eval (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 o)
    (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32) :
    kLo.eval env = BitVec.ofNat 64 ((fp + o) % 2 ^ 32 % 64) := by
  have h := kSym_eval h30 h33 hfp ho
  have hk := Nat.mod_lt (fp + o) (show 0 < 2 ^ 32 by decide)
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .and .W32 (kSym.eval env) (BitVec.ofNat 64 63)).toNat = _
  rw [h]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), Nat.mod_eq_of_lt hk,
    show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The stride's address.** -/
theorem strideSym_eval (h30 : env.vars 30 = BitVec.ofNat 64 fp)
    (h33 : env.vars 33 = BitVec.ofNat 64 o) (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32)
    (hk : fp + o < 268435456) :
    strideSym.eval env = env.vars 35 + BitVec.ofNat 64 (8 * ((fp + o) / 64)) := by
  show env.vars 35 + BinOp.apply .mul .W64 (kHi.eval env) (BitVec.ofNat 64 8) = _
  rw [kHi_eval h30 h33 hfp ho, Nat.mod_eq_of_lt (by omega)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega)]
  omega

/-- **The first power's address.** -/
theorem firstSym_eval (h30 : env.vars 30 = BitVec.ofNat 64 fp)
    (h33 : env.vars 33 = BitVec.ofNat 64 o) (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32)
    (hk : fp + o < 268435456) :
    firstSym.eval env = env.base 3 + BitVec.ofNat 64 (136 + 8 * ((fp + o) % 64)) := by
  show env.base 3 + BitVec.ofInt 64 0 +
      BinOp.apply .mul .W64 (kLo.eval env) (BitVec.ofNat 64 8) + BitVec.ofNat 64 136 = _
  rw [kLo_eval h30 h33 hfp ho, Nat.mod_eq_of_lt (show fp + o < 2 ^ 32 by omega),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_add]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), toNat_ofNat_lt (by decide),
    toNat_ofNat_lt (by omega)]
  omega

/-- **The cover test** `k / 64 < strides.len()`, `k < 2 ^ 28`. -/
theorem cover_eval (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 o)
    (hfp : fp < 2 ^ 32) (ho : o < 2 ^ 32) (hk : fp + o < 268435456) {ns : Nat}
    (h34 : env.vars 34 = BitVec.ofNat 64 ns) (hns : ns < 2 ^ 64) :
    (SBool.cmp .ult .W64 kHi (.var 34)).eval env = decide ((fp + o) / 64 < ns) := by
  show CmpOp.apply .ult .W64 (kHi.eval env) (env.vars 34) = _
  rw [kHi_eval h30 h33 hfp ho, h34, Nat.mod_eq_of_lt (by omega), ult_ofNat (by omega) hns]

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
