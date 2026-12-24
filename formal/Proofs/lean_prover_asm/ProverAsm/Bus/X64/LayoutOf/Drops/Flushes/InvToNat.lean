module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Inv

/-!
# `drop_glue::<Flushes>`: a word is below a phase's block
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

theorem toNat_lt (x : BitVec 64) : x.toNat < blk :=
  Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by decide))


theorem blk_eq : blk = 2 ^ 64 * 64 := by
  unfold blk; rw [show 70 = 64 + 6 from rfl, Nat.pow_add]

/-- A row loop's measure is within a phase. -/
theorem row_lt (x : BitVec 64) {c : Nat} (hc : c ≤ 2) : 3 * x.toNat + c < blk := by
  have := x.isLt
  rw [blk_eq]
  omega

end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
