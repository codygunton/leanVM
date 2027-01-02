module

public import ProverAsm.Bus.X64.Sort.Cells.Tac
import ProverAsm.Heavy

/-!
# Equations of addresses with many steps

`adi`: an address that the code moves by many steps, forward and back, is one address and one integer offset, so an equation of two is an equation of integers.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem oN (n : Nat) : BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) := (BitVec.ofInt_natCast 64 n).symm
theorem oI_add (a b : Int) : BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := (BitVec.ofInt_add _ _).symm
theorem oI_mul (a b : Int) : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) := (BitVec.ofInt_mul _ _).symm
theorem oI_neg (a : Int) : -BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := (BitVec.ofInt_neg).symm
theorem oI_sub (a b : Int) : BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by rw [BitVec.sub_eq_add_neg, oI_neg, oI_add]; rfl
theorem oI_subx (x : BitVec 64) (b : Int) : x - BitVec.ofInt 64 b = x + BitVec.ofInt 64 (-b) := by rw [BitVec.sub_eq_add_neg, oI_neg]
theorem oI_eq (x : BitVec 64) {a b : Int} (h : a = b) : x + BitVec.ofInt 64 a = x + BitVec.ofInt 64 b := by rw [h]

/-- An equation of addresses, as one of integer offsets from one address. -/
macro "adi" : tactic => `(tactic| (simp only [oN, oI_add, oI_sub, oI_mul, oI_neg, BitVec.add_assoc, oI_subx]; refine oI_eq _ ?_; omega))

theorem mg_lt {n : Nat} (h : n < 4) : bop .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  have : ∀ n < 4, bop .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by decide
  exact this n h

/-- The flag byte that a check of both ends leaves: none set. -/
theorem flag_none (x : BitVec 64) : cop .eq .W8 (bop .and .W8 (bop .merge .W8 x (BitVec.ofNat 64 0)) (bop .merge .W8 x (BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true := by
  have e : low .W8 (bop .merge .W8 x (BitVec.ofNat 64 0)) = BitVec.ofNat 8 0 := by
    show low .W8 (x.replaceLow (low .W8 (BitVec.ofNat 64 0))) = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi : i < 8 := hi
    simp only [low, BitVec.replaceLow, Width.bits, BitVec.getLsbD_setWidth, BitVec.append_eq, BitVec.getLsbD_append]
    simp [hi]
  show decide (low .W8 (ext .W8 (low .W8 (bop .merge .W8 x (BitVec.ofNat 64 0)) &&& low .W8 (bop .merge .W8 x (BitVec.ofNat 64 0)))) = low .W8 (BitVec.ofNat 64 0)) = true
  rw [e]
  decide

end

end ProverAsm.Bus.X64.Sort.Cells
