module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# Part of `Arith` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith`:
`eq32`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegRun
open LeanVM.Parameters

public section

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

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
