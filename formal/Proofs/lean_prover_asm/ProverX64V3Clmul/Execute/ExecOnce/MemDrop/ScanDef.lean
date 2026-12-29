module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.LinksDef

/-!
# Part of `Scan` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Scan`:
`align16`, `sub_sub_ofNat`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

open ProverX64V3Clmul.Execute.ExecuteMemMem

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr

public section

/-- `a - ofNat x - ofNat y = a - ofNat (x + y)`. -/
theorem sub_sub_ofNat (a : BitVec 64) (x y : Nat) :
    a - BitVec.ofNat 64 x - BitVec.ofNat 64 y = a - BitVec.ofNat 64 (x + y) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add]

/-- A 16-aligned base satisfies `alignFact`. -/
theorem align16 [Kraken.Labels] {env : Env} {r : Nat} (h : (env.base r).toNat % 16 = 0) :
    ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
    show (16 - 1) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h]
  decide

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
