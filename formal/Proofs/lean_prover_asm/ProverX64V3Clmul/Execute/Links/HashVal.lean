module

public import ProverX64V3Clmul.Execute.Links.Values
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Values

/-!
# `link` (x86-64): the key's hash

A copy of the push starts with `Fold`'s hash of the cell `c`, its product by the multiplier `K`: the
two halves xored (`hashY`), the low half's top 7 bits (`h2Y`, the hash's `h2`) and `h2` in each byte
of XMM0 (`h2YL`). `K` is a literal in `Segment::link` and in `Mem::link`'s first copy, and R9 in its
second.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Segments (foldHash)
open ProverAsm.Runtime.HashTable (foldHash32)
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte H2At foldC foldHash_lo_hi hi_lt h2_eq
  toNat_ushiftRight' rep8bv_byte)
open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL byteV_onesL)

@[expose] public section

/-- `Fold`'s multiplier. -/
def kY : Sym := .lit 11400714819323198485

/-- The hash of `c`: the halves of the product by `K` xored. -/
def hashY (K c : Sym) : Sym := .bin .xor .W64 (.bin .mulhi .W64 K c) (.bin .mul .W64 K c)

/-- The low half's top 7 bits. -/
def h2Y (K c : Sym) : Sym := .bin .shr .W64 (.bin .mul .W64 K c) (.lit 57)

/-- XMM0 after `vpbroadcastb`. -/
def h2YL (K c : Sym) : List Sym := mkLanes 2 fun _ ↦ rep8 (mkUn .trunc .W8 (.un .trunc .W32 (h2Y K c)))

end

public section

variable [Kraken.Labels] {env : Env} {K c : Sym} {x : UInt32}

theorem kY_eval : kY.eval env = foldC := rfl

/-- **The hash's value.** -/
theorem eval_hashY (hK : K.eval env = foldC) (hc : c.eval env = BitVec.ofNat 64 x.toNat) :
    (hashY K c).eval env = BitVec.ofNat 64 (foldHash32 x) := by
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt
  show _ = BitVec.ofNat 64 (foldHash x.toNat)
  generalize x.toNat = x at hx hc ⊢
  have hxl : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have hh := hi_lt hx
  have hmh : BitVec.ofInt 64 ((foldC.unsigned * (BitVec.ofNat 64 x).unsigned) >>> (64 : Nat)) =
      BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) := by
    simp only [BitVec.unsigned, BitVec.toNat_ofNat, hxl]
    rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.ofInt_natCast]
  simp only [hashY, Sym.eval, hK, hc]
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits]
  rw [hmh, foldHash_lo_hi hx]
  apply BitVec.eq_of_toNat_eq
  have hlt : foldC.toNat * x % 2 ^ 64 ^^^ foldC.toNat * x / 2 ^ 64 < 2 ^ 64 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  simp only [BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, hxl]
  rw [Nat.mod_eq_of_lt (show foldC.toNat * x / 2 ^ 64 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt,
    Nat.xor_comm]

/-- **The low half's top 7 bits are the hash's `h2`.** -/
theorem eval_h2Y (hK : K.eval env = foldC) (hc : c.eval env = BitVec.ofNat 64 x.toNat) :
    ((h2Y K c).eval env).toNat = (ProverAsm.Runtime.HashTable.h2 (foldHash32 x)).toNat := by
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt
  show _ = (ProverAsm.Model.Segments.h2 (foldHash x.toNat)).toNat
  generalize x.toNat = x at hx hc ⊢
  rw [h2_eq hx]
  simp only [h2Y, Sym.eval, hK, hc, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl, toNat_ushiftRight',
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow]

/-- **XMM0's bytes are the hash's `h2`.** -/
theorem h2At_of_h2YL (hK : K.eval env = foldC) (hc : c.eval env = BitVec.ofNat 64 x.toNat)
    {z : BitVec 512} (hv : VecOk env (h2YL K c) z) :
    H2At z (ProverAsm.Runtime.HashTable.h2 (foldHash32 x)).toNat := by
  intro q hq
  rw [vbyte, hv (q / 8) (by omega)]
  have hl : vlaneAt (h2YL K c) (q / 8) = rep8 (mkUn .trunc .W8 (.un .trunc .W32 (h2Y K c))) := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, h2YL, mkLanes, h]
  have he : (Sym.un .trunc .W32 (h2Y K c)).eval env = UnOp.apply .trunc .W32 ((h2Y K c).eval env) :=
    rfl
  have hlt := (ProverAsm.Runtime.HashTable.h2 (foldHash32 x)).toNat_lt
  rw [hl, eval_rep8, rep8bv_byte _ (Nat.mod_lt _ (by decide)), toNat_low, he]
  simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]
  rw [eval_h2Y hK hc]
  omega

/-- **XMM1 all ones.** -/
theorem h2At_ones {z : BitVec 512} (hv : VecOk env onesL z) : H2At z 0xFF := by
  intro q hq
  rw [vbyte, hv (q / 8) (by omega)]
  exact byteV_onesL (env := env) hq

end

end ProverX64V3Clmul.Execute.Links
