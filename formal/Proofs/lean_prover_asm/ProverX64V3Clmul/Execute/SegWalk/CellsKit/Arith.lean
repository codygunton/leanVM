module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith
import Mathlib.Tactic.Ring
public import ProverX64V3Clmul.Execute.SegWalk.Op

/-!
# `walk::<Segment>`'s cell-address checks (x86-64): the code's arithmetic

A cell as the code adds it (`cellS`, `cellLoS`, `cellHiS`), `fp` plus a `u32`; its test against
`MAX_CELLS` (`cellLt`); the op's words the dispatch leaves in R8, R13 and at `48(%rsp)`
(`OpRegs`): the `u32` at `4`, the word at `8`, and that word's halves, the `u32`s at `8` and `12`
(`hiOf`, `vals`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellsKit

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt ult_ofNat wordOfN_lt)
open ProverAsm.Runtime (wordOf)

@[expose] public section

/-- The op's word at `8`'s high `u32`, `48(%rsp)` at the entry (`OpRegs.hi`). -/
def hiOf (c : OpCtx) : Nat := opWord c 8 8 / 2 ^ 32

end

public section

variable [Kraken.Labels] {env : Env} {fp x w y : Nat}

/-- **Register `j` plus `fp`**, both `u32`s. -/
theorem cellS_eval {j : Nat} (hj : env.vars j = BitVec.ofNat 64 x)
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (hx : x < 2 ^ 32) (hfp : fp < 2 ^ 32) :
    (cellS j).eval env = BitVec.ofNat 64 (x + fp) := by
  apply BitVec.eq_of_toNat_eq
  simp only [cellS, fpS, Sym.eval, BinOp.apply, low, ext, hj, h30, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_add]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **`fp` plus the low `u32` of register `j`'s `w`.** -/
theorem cellLoS_eval {j : Nat} (hj : env.vars j = BitVec.ofNat 64 w)
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (hw : w < 2 ^ 64) (hfp : fp < 2 ^ 32) :
    (cellLoS j).eval env = BitVec.ofNat 64 (fp + w % 2 ^ 32) := by
  have hm := Nat.mod_lt w (show 0 < 2 ^ 32 by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [cellLoS, fpS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, hj, h30, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_setWidth]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt hw, toNat_ofNat_lt (by omega)]
  omega

/-- **`fp` plus ghost `j`'s `y`**, both `u32`s. -/
theorem cellHiS_eval {j : Nat} (hj : env.vars j = BitVec.ofNat 64 y)
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (hy : y < 2 ^ 32) (hfp : fp < 2 ^ 32) :
    (cellHiS j).eval env = BitVec.ofNat 64 (fp + y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [cellHiS, fpS, Sym.eval, BinOp.apply, low, ext, hj, h30, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **A cell's test against `MAX_CELLS`.** -/
theorem cellLt_eval {s : Sym} {v : Nat} (h : s.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (cellLt s).eval env = decide (v < 268435456) := by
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

/-- **The op's three `u32`s** at `4`, `8` and `12`, and `fp`, below `2 ^ 32`; the op's word at `8`
below `2 ^ 64`, its low `u32` the one at `8`. -/
theorem vals {c : OpCtx} (H : OpPre c) {a b c' : Nat} (ha : opWord c 4 4 = a)
    (hb : opWord c 8 4 = b) (hc : opWord c 12 4 = c') :
    c.fp < 2 ^ 32 ∧ a < 2 ^ 32 ∧ opWord c 8 8 < 2 ^ 64 ∧ c' < 2 ^ 32 ∧
      opWord c 8 8 % 2 ^ 32 = b := by
  have h8 : opWord c 8 8 < 2 ^ 64 := by
    have := wordOfN_lt c.m0.dmem (c.q + BitVec.ofNat 64 8) 8
    unfold opWord; omega
  refine ⟨H.locals.fpLt, ?_, h8, ?_, by rw [← opWord_lo, hb]⟩
  · have := wordOfN_lt c.m0.dmem (c.q + BitVec.ofNat 64 4) 4
    rw [← ha]; unfold opWord; omega
  · rw [← hc, opWord_hi]; omega

end

end ProverX64V3Clmul.Execute.SegWalk.CellsKit
