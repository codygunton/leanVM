module

public import ProverAsm.Runtime.X64.Topology.Effect
public import ProverAsm.Runtime.X64.Topology.HashSet.Values

/-!
# Dropping an `io::Error` runs no code

`perf_cores` drops an `io::Error` in nine places: it tests the low two bits of the word and calls the destructor of a
boxed error if they are `1`. No error here is boxed (`IoErrOk`), so that call is never reached: `boxed` is what the two
tests before it say. `tag_code`: an operating system's code has tag `2`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.HashSet (ne64)

public section

section
variable [Kraken.Labels] {env : Env} {a : Sym}

/-- The rest by `4`, on 32 bits. -/
theorem and3 : (Sym.bin .and .W32 (.un .trunc .W32 a) (.lit 3)).eval env =
    BitVec.ofNat 64 ((a.eval env).toNat % 4) := by
  apply BitVec.eq_of_toNat_eq
  have h3 : ((BitVec.ofNat 64 3).toNat) % 2 ^ Width.bits .W32 = 2 ^ 2 - 1 := by decide
  have h5 : (a.eval env).toNat % 4 < 2 ^ 64 := by omega
  simp only [Sym.eval, BinOp.apply, UnOp.apply]
  rw [toNat_ext, BitVec.toNat_and, toNat_low, toNat_low, toNat_ext, toNat_low, h3, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h5]
  simp only [Width.bits]
  omega

/-- **The destructor's call is for a boxed error only.** -/
theorem boxed (h1 : (SBool.cmp .ult .W32 (.un .trunc .W32 (.bin .add .W64 (.bin .and .W32 (.un .trunc .W32 a) (.lit 3))
      (.lit 18446744073709551614))) (.lit 2)).eval env = false)
    (h2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .and .W32 (.un .trunc .W32 a) (.lit 3))
      (.bin .and .W32 (.un .trunc .W32 a) (.lit 3))) (.lit 0)).eval env = false) : (a.eval env).toNat % 4 = 1 := by
  have h3 := ne64 h2
  have h4 : CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
      ((Sym.bin .and .W32 (.un .trunc .W32 a) (.lit 3)).eval env) (BitVec.ofNat 64 18446744073709551614)))
      (BitVec.ofNat 64 2) = false := h1
  rw [and3] at h3 h4
  have h5 : (a.eval env).toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize (a.eval env).toNat % 4 = y at h3 h4 h5 ⊢
  have h6 : ∀ y < 4, BitVec.ofNat 64 y ≠ 0 → CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
      (BitVec.ofNat 64 y) (BitVec.ofNat 64 18446744073709551614))) (BitVec.ofNat 64 2) = false → y = 1 := by
    decide +kernel
  exact h6 y h5 h3 h4

/-- An operating system's code, as `io::Error::from_raw_os_error` packs it. -/
theorem tag_code : ((Sym.bin .or .W64 (.bin .shl .W64 a (.lit 32)) (.lit 2)).eval env).toNat % 4 = 2 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide, BitVec.toNat_or, show (4 : Nat) = 2 ^ 2 from rfl,
    Nat.or_mod_two_pow, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (BitVec.ofNat 64 2).toNat % 2 ^ 2 = 2 by decide,
    show ((a.eval env).toNat * 2 ^ 32) % 2 ^ 64 % 2 ^ 2 = 0 by omega]
  rfl

end

end

end ProverAsm.Runtime.Topo.PerfCores
