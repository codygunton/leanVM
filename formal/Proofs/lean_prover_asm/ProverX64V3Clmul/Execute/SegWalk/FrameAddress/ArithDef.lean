module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# Part of `Arith` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith`:
`toNat_ofNat_lt`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym

public section

variable [Kraken.Labels] {env : Env} {fp o : Nat}

omit [Kraken.Labels] in
theorem toNat_ofNat_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
