module

public import ProverAsm.Bus.X64.Sort.SmallP.Mem

/-!
# The small sorts' tests and aliases, for any element

What the small sorts' leaves (`SmallP`, `QsU.Small`) test the way the code computes it: a length's parity (`ev_odd`).
`Mem` has the tests that `SmallE` shares.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Kraken.Labels] {E : Env}

/-- The length's parity, as `test $1`. -/
theorem ev_odd {j n : Nat} (h4 : E.vars j = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0)).eval E = decide (n % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.vars j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [h4]
  simp only [BinOp.apply, CmpOp.apply, low, ext]
  by_cases h : n % 2 = 0
  · rw [decide_eq_true h]
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits] at this
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod] at this
    omega

end

end

end ProverAsm.Bus.X64.Sort.SmallP
