module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith
import Mathlib.Tactic.Ring
public import ProverX64V3Clmul.Execute.SegWalk.Op

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: the code's arithmetic

The three cells as the code adds them (`aaS`, `abS`, `acS`), each `fp` plus a `u32`, the tests
against `MAX_CELLS` (`2 ^ 28`), and the tag's byte (`tagS`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Cells

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt ult_ofNat wordOfN_lt)
open ProverAsm.Runtime (wordOf)

public section

variable [Kraken.Labels] {env : Env} {fp x w y : Nat}

/-- **`aa = a + fp`**, both `u32`s. -/
theorem aaS_eval (h8 : env.vars 8 = BitVec.ofNat 64 x) (h30 : env.vars 30 = BitVec.ofNat 64 fp)
    (hx : x < 2 ^ 32) (hfp : fp < 2 ^ 32) : aaS.eval env = BitVec.ofNat 64 (x + fp) := by
  apply BitVec.eq_of_toNat_eq
  simp only [aaS, fpS, Sym.eval, BinOp.apply, low, ext, h8, h30, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_add]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **`ab = fp + b`**, `b` the low `u32` of R13's `w`. -/
theorem abS_eval (h13 : env.vars 13 = BitVec.ofNat 64 w) (h30 : env.vars 30 = BitVec.ofNat 64 fp)
    (hw : w < 2 ^ 64) (hfp : fp < 2 ^ 32) : abS.eval env = BitVec.ofNat 64 (fp + w % 2 ^ 32) := by
  have hm := Nat.mod_lt w (show 0 < 2 ^ 32 by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [abS, fpS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, h13, h30, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_setWidth]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt hw, toNat_ofNat_lt (by omega)]
  omega

/-- **`ac = fp + c`**, `c` the `u32` in the word at `48(%rsp)`. -/
theorem acS_eval (h33 : env.vars 33 = BitVec.ofNat 64 y) (h30 : env.vars 30 = BitVec.ofNat 64 fp)
    (hy : y < 2 ^ 32) (hfp : fp < 2 ^ 32) : acS.eval env = BitVec.ofNat 64 (fp + y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [acS, fpS, Sym.eval, BinOp.apply, low, ext, h33, h30, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_add]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **A cell's test against `MAX_CELLS`.** -/
theorem lt_eval {s : Sym} {v : Nat} (h : s.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (SBool.cmp .ult .W64 s (.lit 268435456)).eval env = decide (v < 268435456) := by
  show CmpOp.apply .ult .W64 (s.eval env) (BitVec.ofNat 64 268435456) = _
  rw [h, ult_ofNat hv (by decide)]

/-! ## The op's words -/

omit [Kraken.Labels] in
/-- A word of `n + n'` bytes is its first `n` and then its next `n'`. -/
theorem wordOf_add (d : DataMem) (a : BitVec 64) (n n' : Nat) :
    wordOf d a (n + n') = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) n' := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.pow_add]
  ring

omit [Kraken.Labels] in
/-- The low `u32` of the op's word at `8` is its `u32` at `8`. -/
theorem opWord_lo (c : OpCtx) : opWord c 8 4 = opWord c 8 8 % 2 ^ 32 := by
  have h := wordOf_add c.m0.dmem (c.q + BitVec.ofNat 64 8) 4 4
  unfold opWord
  rw [h, show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (wordOfN_lt _ _ 4)]

omit [Kraken.Labels] in
/-- The high `u32` of the op's word at `8` is its `u32` at `12`. -/
theorem opWord_hi (c : OpCtx) : opWord c 12 4 = opWord c 8 8 / 2 ^ 32 := by
  have h := wordOf_add c.m0.dmem (c.q + BitVec.ofNat 64 8) 4 4
  unfold opWord
  rw [h, show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (wordOfN_lt _ _ 4), Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The tag**, DIL. -/
theorem tagS_eval : (tagS.eval env).toNat = (env.vars 5).toNat % 256 := by
  simp only [tagS, Sym.eval, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Cells
