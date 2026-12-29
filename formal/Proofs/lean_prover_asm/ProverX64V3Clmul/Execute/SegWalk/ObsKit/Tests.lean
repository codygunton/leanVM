module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Eval
public import ProverAsm.Model.Execute.Model

/-!
# A bit or limb hint's tests on its bits' base (x86-64)

The tests rustc emits for `bits_base(fp, bits, nbits)` and `run_at` after a bit or limb handler's
hint is read again (region 2 the hint; ghost `55` `fp`): the destination's tag (`tagC`), a stack
run past `MAX_CELLS` (`runC`), `nbits = 0` (`zeroC`), the heap pointer's cell past `MAX_CELLS`
(`cellC`), `heap_base`'s result an error (`nicheC`, its tag the low `u32` of ghost `27`), the heap
run past `MAX_CELLS` (`runHC j`, the base the high `u32` of ghost `27`, `nbits` ghost `j`). Each
`_eval` gives the test's value from the fields' values.

- `low32_ofNat`, `eq32`, `ult32`: 32-bit comparisons of `u32` values;
- `add64`, `past_eval`, `bytes_eval`: sums, a run's end past `MAX_CELLS`, a ghost's bytes.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt ult_ofNat)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (eq64)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- The hint's tag test (`cmpl $1, 12(%rax)`). -/
def tagC : SBool := (SBool.cmp .eq .W32 (.load 2 12 4) (.lit 1)).not

/-- The stack run's end, `fp + base + nbits`. -/
def runS : Sym := .bin .add .W64 (.bin .add .W64 (.var 55) (.load 2 16 4)) (.load 2 8 4)

/-- The stack run past `MAX_CELLS` (`ja`). -/
def runC : SBool :=
  (SBool.cmp .ult .W64 runS (.lit 268435456)).not.and (SBool.cmp .eq .W64 runS (.lit 268435456)).not

/-- `nbits = 0` (`testl %ebx, %ebx`). -/
def zeroC : SBool := SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 8 4) (.load 2 8 4)) (.lit 0)

/-- The hint's offset, `fp + offset`: the stack run's base or the heap pointer's cell. -/
def offH : Sym := .bin .add .W64 (.var 55) (.load 2 16 4)

/-- The heap pointer's cell past `MAX_CELLS` (`jae`). -/
def cellC : SBool := (SBool.cmp .ult .W64 offH (.lit 268435456)).not

/-- `heap_base`'s result an error (`cmpl $-1, %eax`). -/
def nicheC : SBool :=
  (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 27)) (.lit 18446744073709551615)).not

/-- The heap run's end, `base + nbits`, `nbits` in ghost `j`. -/
def runH (j : Nat) : Sym := .bin .add .W64 (.un (.bytes 4 4) .W64 (.var 27)) (.var j)

/-- The heap run past `MAX_CELLS` (`ja`). -/
def runHC (j : Nat) : SBool :=
  (SBool.cmp .ult .W64 (runH j) (.lit 268435456)).not.and
    (SBool.cmp .eq .W64 (runH j) (.lit 268435456)).not

end

public section

theorem low32_ofNat (a : Nat) : low .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem eq32 {x y : BitVec 64} {a b : Nat} (hx : low .W32 x = BitVec.ofNat 32 a)
    (hy : low .W32 y = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 x y = decide (a = b) := by
  simp only [CmpOp.apply, hx, hy]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega)
    simp [h, this]

theorem ult32 {x y : BitVec 64} {a b : Nat} (hx : low .W32 x = BitVec.ofNat 32 a)
    (hy : low .W32 y = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 x y = decide (a < b) := by
  simp only [CmpOp.apply, hx, hy, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

/-- A value's low half (`trunc`), as a number. -/
theorem trunc_toNat (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

theorem add64 (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_add]

/-- A run's end past `MAX_CELLS`, as the code tests it. -/
theorem past_eval {a : Nat} (ha : a < 2 ^ 64) :
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 268435456) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 268435456)) =
      decide (maxCells < a) := by
  rw [ult_ofNat ha (by decide), eq64 ha (show 268435456 < 2 ^ 64 by decide)]
  show _ = decide (268435456 < a)
  by_cases h1 : a < 268435456 <;> by_cases h2 : a = 268435456 <;> simp [h1, h2] <;> omega

variable [Kraken.Labels] {env : Env}

theorem bytes_eval (j o : Nat) :
    (Sym.un (.bytes o 4) .W64 (.var j)).eval env =
      BitVec.ofNat 64 ((env.vars j).toNat / 2 ^ (8 * o) % 2 ^ 32) := rfl

theorem tagC_eval {t : Nat} (h : env.load 2 12 4 = BitVec.ofNat 64 t) (ht : t < 2 ^ 32) :
    tagC.eval env = !decide (t = 1) := by
  simp only [tagC, SBool.eval, Sym.eval, h]
  rw [eq32 (low32_ofNat _) (low32_ofNat _) ht (by decide)]

theorem runC_eval {a b n : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h16 : env.load 2 16 4 = BitVec.ofNat 64 b) (h8 : env.load 2 8 4 = BitVec.ofNat 64 n)
    (hlt : a + b + n < 2 ^ 64) : runC.eval env = decide (maxCells < a + b + n) := by
  simp only [runC, runS, SBool.eval, Sym.eval, h55, h16, h8, add64]
  exact past_eval hlt

theorem zeroC_eval {n : Nat} (h8 : env.load 2 8 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    zeroC.eval env = decide (n = 0) := by
  simp only [zeroC, SBool.eval, Sym.eval, h8]
  refine eq32 ?_ (low32_ofNat 0) hn (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.and_self, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

theorem offH_eval {a b : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h16 : env.load 2 16 4 = BitVec.ofNat 64 b) : offH.eval env = BitVec.ofNat 64 (a + b) := by
  simp only [offH, Sym.eval, h55, h16, add64]

theorem cellC_eval {a b : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h16 : env.load 2 16 4 = BitVec.ofNat 64 b) (hlt : a + b < 2 ^ 64) :
    cellC.eval env = !decide (a + b < maxCells) := by
  simp only [cellC, SBool.eval]
  rw [offH_eval h55 h16]
  show (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (a + b)) (BitVec.ofNat 64 268435456)) = _
  rw [ult_ofNat hlt (by decide)]
  rfl

theorem nicheC_eval {t : Nat} (h : (env.vars 27).toNat % 2 ^ 32 = t) :
    nicheC.eval env = !decide (t = 2 ^ 32 - 1) := by
  have ht : t < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  simp only [nicheC, SBool.eval]
  rw [bytes_eval, Nat.mul_zero, Nat.pow_zero, Nat.div_one, h]
  show (!CmpOp.apply .eq .W32 (BitVec.ofNat 64 t) (BitVec.ofNat 64 18446744073709551615)) = _
  rw [eq32 (low32_ofNat _) (show low .W32 (BitVec.ofNat 64 18446744073709551615) =
    BitVec.ofNat 32 (2 ^ 32 - 1) by decide) ht (by decide)]

theorem runHC_eval {j b n : Nat} (h27 : (env.vars 27).toNat / 2 ^ 32 = b)
    (hj : env.vars j = BitVec.ofNat 64 n) (hb : b < 2 ^ 32) (hn : n < 2 ^ 32) :
    (runHC j).eval env = decide (maxCells < b + n) := by
  simp only [runHC, runH, SBool.eval]
  show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64
      ((Sym.un (.bytes 4 4) .W64 (.var 27)).eval env) (env.vars j)) (BitVec.ofNat 64 268435456) &&
    !CmpOp.apply .eq .W64 (BinOp.apply .add .W64
      ((Sym.un (.bytes 4 4) .W64 (.var 27)).eval env) (env.vars j)) (BitVec.ofNat 64 268435456)) = _
  rw [bytes_eval, show (8 : Nat) * 4 = 32 from rfl, h27, Nat.mod_eq_of_lt hb, hj, add64]
  exact past_eval (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
