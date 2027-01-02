module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MapsHead
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewLoop
import ProverAsm.Heavy

/-!
# The numbers of `RowMaps::new`'s head (x86-64)

With `2 ^ (T + 4)` instances, `5 ≤ T ≤ 51`: a segment of the first table has `2 ^ (T - 4)` rows, there are two segments, and the table has `4800 * 2 ^ (T - 3)` words.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open Round

public section

variable [Kraken.Labels] {env : Env} {T : Nat}

/-- The number of variables, from the low byte of its word. -/
theorem nLogS_val (h : ((fL 1392).eval env).toNat % 256 = T + 4) (hT : T ≤ 51) : nLogS.eval env = BitVec.ofNat 64 (T + 4) := by
  show BinOp.apply .and .W32 ((fL 1392).eval env) (BitVec.ofNat 64 63) = _
  generalize (fL 1392).eval env = w at h
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 63 % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [Kraken.Labels] in
theorem rows_num : ∀ T < 52, 5 ≤ T → BinOp.apply .and .W64 (BitVec.ofNat 64 72057594037927934) (BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (T + 4))) (BitVec.ofNat 64 8)) =
    BitVec.ofNat 64 (2 ^ (T - 4)) := by decide +kernel

omit [Kraken.Labels] in
theorem tab_num : ∀ T < 52, 5 ≤ T → BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 (2 ^ (T - 4))) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4800) = BitVec.ofNat 64 (4800 * 2 ^ (T - 3)) := by decide +kernel

/-- **A segment's rows.** -/
theorem mS_val (h : ((fL 1392).eval env).toNat % 256 = T + 4) (h5 : 5 ≤ T) (hT : T ≤ 51) : mS.eval env = BitVec.ofNat 64 (2 ^ (T - 4)) := by
  show BinOp.apply .and .W64 _ (BinOp.apply .shr .W64 (BinOp.apply .shl .W64 _ (nLogS.eval env)) _) = _
  rw [nLogS_val h hT]
  exact rows_num T (by omega) h5

/-- **Two segments**, from the quotient `24 / 12` in AL. -/
theorem segS_val (h : (env.regs .rax).setWidth 8 = BitVec.ofNat 8 2) : segS.eval env = BitVec.ofNat 64 1 := by
  have e : (Sym.un (.zext .W8) .W32 (.reg .rax)).eval env = BitVec.ofNat 64 2 := by
    apply BitVec.eq_of_toNat_eq
    show ((UnOp.zext .W8).apply .W32 (env.regs .rax)).toNat = _
    rw [zext8_toNat]
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_setWidth] at this
  show BinOp.apply .sub .W64 _ (UnOp.apply .clz .W64 (BinOp.apply .sub .W64 ((Sym.un (.zext .W8) .W32 (.reg .rax)).eval env) _)) = _
  rw [e]
  exact (by decide : BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .clz .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 1))) = BitVec.ofNat 64 1)

/-- **The table's words.** -/
theorem tabS_val (h : (env.regs .rax).setWidth 8 = BitVec.ofNat 8 2) (h14 : env.regs .r14 = BitVec.ofNat 64 (2 ^ (T - 4))) (h5 : 5 ≤ T) (hT : T ≤ 51) : tabS.eval env = BitVec.ofNat 64 (4800 * 2 ^ (T - 3)) := by
  show BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.regs .r14) (segS.eval env)) _ = _
  rw [segS_val h, h14]
  exact tab_num T (by omega) h5

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.mS_val
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.tabS_val
