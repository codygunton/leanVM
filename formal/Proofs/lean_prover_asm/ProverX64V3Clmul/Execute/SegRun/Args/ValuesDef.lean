module

public import ProverX64V3Clmul.Execute.SegRun.Args.WalksDef
public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverX64V3Clmul.Pool.Fixups.FixValues

/-!
# Part of `Values` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Args.Values`:
`eval_mulhiK`, `eval_mulK`, `hash_halves`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE
open ProverX64V3Clmul.Pool.Fixups (foldC foldHash_lo_hi hi_lt)
open ProverAsm.Model.Segments (foldHash)

public section

variable [Kraken.Labels] (env : Env)

theorem eval_mulK {s : Sym} {x : Nat} (hs : s.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (Sym.bin .mul .W64 foldK s).eval env = BitVec.ofNat 64 (foldC.toNat * x % 2 ^ 64) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, foldK]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, foldC, Width.bits]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_mod]

theorem eval_mulhiK {s : Sym} {x : Nat} (hs : s.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (Sym.bin .mulhi .W64 foldK s).eval env = BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) := by
  have hxl : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, foldK, Width.bits]
  simp only [BitVec.unsigned, BitVec.toNat_ofNat, hxl]
  rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.ofInt_natCast]
  rfl

omit [Kraken.Labels] in
/-- **`Fold`'s hash** from the halves of the 128-bit product. -/
theorem hash_halves {x : Nat} (hx : x < 2 ^ 32) :
    BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) ^^^ BitVec.ofNat 64 (foldC.toNat * x % 2 ^ 64) =
      BitVec.ofNat 64 (foldHash x) := by
  have hh := hi_lt hx
  rw [foldHash_lo_hi hx]
  apply BitVec.eq_of_toNat_eq
  have hlt : foldC.toNat * x % 2 ^ 64 ^^^ foldC.toNat * x / 2 ^ 64 < 2 ^ 64 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show foldC.toNat * x / 2 ^ 64 < 2 ^ 64 by omega),
    Nat.mod_mod, Nat.mod_eq_of_lt hlt, Nat.xor_comm]

end

end ProverX64V3Clmul.Execute.SegRun.Args
