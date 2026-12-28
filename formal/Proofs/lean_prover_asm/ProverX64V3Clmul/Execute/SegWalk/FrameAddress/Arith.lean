module

public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.Cfg.Got
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the code's arithmetic

The cell `k = fp + offset` as the code adds it (`kSum`, `kSym`), its stride `k / 64` (`kHi`) and
first power `k % 64` (`kLo`), and the two tests: `k < MAX_CELLS` (`2 ^ 28`) and the table's cover
test `k / 64 < strides.len()`.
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
