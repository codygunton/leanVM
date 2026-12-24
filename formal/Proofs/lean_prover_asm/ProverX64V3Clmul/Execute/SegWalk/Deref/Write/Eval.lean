module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: the code's values

The values the write's walks compute from a ghost `x` holding `k` (`pc + 2` in RBP, `fp` at
`64(%rsp)`), as numbers: `k / 64` (`shr64_eval`, `shrT_eval`), `k % 64` (`and64_eval`,
`andT_eval`), the cover test (`cover_eval`), the stride's and the first power's addresses
(`stride_eval`, `first_eval`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt ult_ofNat)

public section

variable [Kraken.Labels] {env : Env} {x : Sym} {k : Nat}

omit [Kraken.Labels] in
theorem shr6 : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := rfl
omit [Kraken.Labels] in
theorem shr6' : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := rfl

/-- **`k / 64`** (`shrq $6`), `k` a word. -/
theorem shr64_eval (hx : x.eval env = BitVec.ofNat 64 k) (hk : k < 2 ^ 64) :
    (Sym.bin .shr .W64 x (.lit 6)).eval env = BitVec.ofNat 64 (k / 64) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W64 (x.eval env) (BitVec.ofNat 64 6)).toNat = _
  rw [hx]
  simp only [BinOp.apply, shr6, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt hk]
  rw [toNat_ofNat_lt (by omega)]

/-- **`k / 64`** (`shrl $6` of the low 32 bits), `k` a `u32`. -/
theorem shrT_eval (hx : x.eval env = BitVec.ofNat 64 k) (hk : k < 2 ^ 32) :
    (Sym.bin .shr .W32 (.un .trunc .W32 x) (.lit 6)).eval env = BitVec.ofNat 64 (k / 64) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (x.eval env)) (BitVec.ofNat 64 6)).toNat = _
  rw [hx]
  simp only [BinOp.apply, UnOp.apply, shr6', low, ext, Width.bits, BitVec.toNat_setWidth]
  have hu : ∀ y : BitVec 32, (y.ushiftRight 6).toNat = y.toNat / 64 := fun y ↦ by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hu, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

/-- **`k % 64`** (`andl $63` of the low 32 bits), `k` a word. -/
theorem and64_eval (hx : x.eval env = BitVec.ofNat 64 k) (hk : k < 2 ^ 64) :
    (Sym.bin .and .W32 x (.lit 63)).eval env = BitVec.ofNat 64 (k % 64) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .and .W32 (x.eval env) (BitVec.ofNat 64 63)).toNat = _
  rw [hx]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [toNat_ofNat_lt hk, toNat_ofNat_lt (by decide),
    show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd k (show 2 ^ 6 ∣ 2 ^ 32 from Nat.pow_dvd_pow 2 (by decide)),
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- **`k % 64`** (`movl`, `andl $63`), `k` a word. -/
theorem andT_eval (hx : x.eval env = BitVec.ofNat 64 k) (hk : k < 2 ^ 64) :
    (Sym.bin .and .W32 (.un .trunc .W32 x) (.lit 63)).eval env = BitVec.ofNat 64 (k % 64) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (x.eval env)) (BitVec.ofNat 64 63)).toNat = _
  rw [hx]
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_and]
  rw [toNat_ofNat_lt hk, toNat_ofNat_lt (by decide),
    show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_ofNat_lt (by omega)]
  omega

/-- **The cover test** `k / 64 < strides.len()`. -/
theorem cover_eval {kHi : Sym} (hHi : kHi.eval env = BitVec.ofNat 64 (k / 64)) (hk : k < 2 ^ 64)
    {ns : Nat} (h57 : env.vars 57 = BitVec.ofNat 64 ns) (hns : ns < 2 ^ 64) :
    (SBool.cmp .ult .W64 kHi (.var 57)).eval env = decide (k / 64 < ns) := by
  show CmpOp.apply .ult .W64 (kHi.eval env) (env.vars 57) = _
  rw [hHi, h57, ult_ofNat (by omega) hns]

/-- **The stride's address** `strides + 8 (k / 64)`. -/
theorem stride_eval {kHi : Sym} (hHi : kHi.eval env = BitVec.ofNat 64 (k / 64))
    (hk : k < 2 ^ 32) :
    (Sym.bin .add .W64 (.var 58) (.bin .mul .W64 kHi (.lit 8))).eval env =
      env.vars 58 + BitVec.ofNat 64 (8 * (k / 64)) := by
  show env.vars 58 + BinOp.apply .mul .W64 (kHi.eval env) (BitVec.ofNat 64 8) = _
  rw [hHi]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega)]
  omega

/-- **The first power's address** `g + 136 + 8 (k % 64)`. -/
theorem first_eval {kLo gt : Sym} (hLo : kLo.eval env = BitVec.ofNat 64 (k % 64)) :
    (Sym.bin .add .W64 (.bin .add .W64 gt (.bin .mul .W64 kLo (.lit 8))) (.lit 136)).eval env =
      gt.eval env + BitVec.ofNat 64 (136 + 8 * (k % 64)) := by
  show gt.eval env + BinOp.apply .mul .W64 (kLo.eval env) (BitVec.ofNat 64 8) +
    BitVec.ofNat 64 136 = _
  rw [hLo, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_add]
  have := Nat.mod_lt k (show 0 < 64 by decide)
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), toNat_ofNat_lt (by decide),
    toNat_ofNat_lt (by omega)]
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
