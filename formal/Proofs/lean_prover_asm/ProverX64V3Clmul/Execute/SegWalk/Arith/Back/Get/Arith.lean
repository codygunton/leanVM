module

public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.Cfg.Got
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith
public import ProverX64V3Clmul.Pool.Basic

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the code's arithmetic

The values the walks' conditions and registers take, as numbers: `u32` and `u64` comparisons,
a cell's page and its offset in the page, the own tests, the state byte's tests, the zero test of
a word's lanes (`E_zero_iff`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt)

open LeanVM.Parameters

open ProverAsm.Model.Execute (CellState)

public section

/-! ## Bits -/

/-- A `u32` comparison of two numbers. -/
theorem ult32 {x y : BitVec 64} {a b : Nat} (hx : low .W32 x = BitVec.ofNat 32 a)
    (hy : low .W32 y = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 x y = decide (a < b) := by
  simp only [CmpOp.apply, hx, hy, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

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

/-- A `u64` comparison of two numbers. -/
theorem ult64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, toNat_ofNat_lt ha,
    toNat_ofNat_lt hb]

theorem eq64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this)
    simp [h, this]

/-- **A cell's page**, `c >> 16` at 32 bits. -/
theorem shr16 {a : Nat} (ha : a < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 16) =
      BitVec.ofNat 64 (a / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, shiftCount, shiftMask, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, pageCells]
  norm_num
  omega

/-- **A cell's offset in its page**, `32 (c % 2^16)`, from its low 16 bits. -/
theorem off32 (a : Nat) :
    BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (cellBytes * (a % pageCells)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, ext, low, Width.bits, shiftCount, shiftMask,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, cellBytes, pageCells]
  norm_num
  omega

/-! ## Loads -/

variable [Kraken.Labels] {env : Env}

/-- **A load of a word in memory.** -/
theorem load_of {r off n v : Nat} {b : BitVec 64} (hb : env.base r = b)
    (hw : ProverAsm.Runtime.WordAt env.mem0 (b + BitVec.ofNat 64 off) n v) :
    (Sym.load r off n).eval env = BitVec.ofNat 64 v := by
  show env.load r off n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, hw.2]

/-! ## The tests -/

variable {a b e x y : Sym} {lo hi c : Nat}

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
