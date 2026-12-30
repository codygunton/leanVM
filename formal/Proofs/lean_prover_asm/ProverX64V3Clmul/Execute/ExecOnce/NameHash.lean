module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopKit
public import Elf.X64.Sym.Basic
import ProverAsm.Heavy

/-!
# The names' hash, as the code computes it

`Fold` (`strFoldHash`) hashes a name byte by byte, then `0xff`. The code's step on the state `h` and the byte `x` is
`foldB h x`: the two halves of the 128-bit product of `x ^ h` by the constant, xored. `foldB_eq` is `foldStep`;
`bytesHash s k` is the state after the first `k` bytes, `bytesHash_succ` one byte more, `strFoldHash_eq` the end.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (foldStep strFoldHash)

@[expose] public section

/-- `Fold`'s constant. -/
def foldK : BitVec 64 := BitVec.ofNat 64 11400714819323198485

/-- **The code's step**, the product's halves xored (`mulx`, `xor`). -/
def foldB (h x : BitVec 64) : BitVec 64 :=
  BinOp.apply .mulhi .W64 foldK (x ^^^ h) ^^^ foldK * (x ^^^ h)

/-- The hash of a name's first `k` bytes. -/
def bytesHash (s : String) (k : Nat) : Nat :=
  (s.toUTF8.toList.take k).foldl (fun h b ↦ foldStep h b.toNat) 0

end

public section

theorem foldStep_lt (h x : Nat) : foldStep h x < 2 ^ 64 := by
  unfold foldStep
  refine Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.div_lt_of_lt_mul ?_)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)

/-- The high half of a product. -/
private theorem mulhi_eq (x y : BitVec 64) :
    BinOp.apply .mulhi .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
  simp [BinOp.apply, low, ext]
  simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow]; norm_cast

/-- **The code's step is `foldStep`.** -/
theorem foldB_eq {h x : Nat} (hh : h < 2 ^ 64) (hx : x < 2 ^ 64) :
    foldB (BitVec.ofNat 64 h) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (foldStep h x) := by
  have hy : (BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 h).toNat = (h ^^^ x) % 2 ^ 64 := by
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hx,
      Nat.xor_comm, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hh hx)]
  have hk : foldK.toNat = 0x9e3779b97f4a7c15 := rfl
  have hd : 0x9e3779b97f4a7c15 * ((h ^^^ x) % 2 ^ 64) / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by decide)) (by decide))
      (by decide))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldStep_lt h x)]
  unfold foldB foldStep
  rw [BitVec.toNat_xor, BitVec.toNat_mul, mulhi_eq, hy, hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
    Nat.mul_comm ((h ^^^ x) % 2 ^ 64), Nat.xor_comm]

theorem bytesHash_zero (s : String) : bytesHash s 0 = 0 := rfl

theorem bytesHash_lt (s : String) : ∀ k, bytesHash s k < 2 ^ 64 := fun k ↦ by
  unfold bytesHash
  generalize s.toUTF8.toList.take k = l
  suffices H : ∀ (l : List UInt8) (h : Nat), h < 2 ^ 64 → l.foldl (fun h b ↦ foldStep h b.toNat) h < 2 ^ 64 from
    H l 0 (by decide)
  intro l
  induction l with
  | nil => exact fun _ h ↦ h
  | cons b l ih => exact fun h _ ↦ ih _ (foldStep_lt h b.toNat)

theorem bytesHash_succ {s : String} {k : Nat} (hk : k < s.toUTF8.toList.length) :
    bytesHash s (k + 1) = foldStep (bytesHash s k) (s.toUTF8.toList[k]).toNat := by
  unfold bytesHash
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]
  rfl

/-- **The whole hash.** -/
theorem strFoldHash_eq (s : String) {n : Nat} (hn : n = s.toUTF8.toList.length) :
    strFoldHash s = foldStep (bytesHash s n) 0xff := by
  unfold strFoldHash bytesHash
  rw [hn, List.take_length]

/-- **One byte hashed**, on the machine's values. -/
theorem foldB_byte {s : String} {k : Nat} (hk : k < s.toUTF8.toList.length) :
    foldB (BitVec.ofNat 64 (bytesHash s k)) (BitVec.ofNat 64 (s.toUTF8.toList[k]).toNat) =
      BitVec.ofNat 64 (bytesHash s (k + 1)) := by
  rw [foldB_eq (bytesHash_lt s k) (Nat.lt_trans (s.toUTF8.toList[k]).toNat_lt (by decide)), bytesHash_succ hk]

/-- **The finish**: the state xored with `0xff`, multiplied. -/
theorem foldB_fin (s : String) {n : Nat} (hn : n = s.toUTF8.toList.length) :
    foldB (BitVec.ofNat 64 (bytesHash s n)) (BitVec.ofNat 64 255) = BitVec.ofNat 64 (strFoldHash s) := by
  rw [foldB_eq (bytesHash_lt s n) (by decide), strFoldHash_eq s hn]

#guard_axioms foldB_byte
#guard_axioms foldB_fin

end

end ProverX64V3Clmul.Execute.ExecOnce
