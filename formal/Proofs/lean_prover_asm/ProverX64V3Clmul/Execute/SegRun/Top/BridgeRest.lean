module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write

/-!
# Part of `Bridge` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Bridge`:
`toNat_sub_ofNat_le`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

public section

variable [Kraken.Labels] {c : Ctx}

omit [Kraken.Labels] in
/-- `x - N` for `N ≤ x`. -/
theorem toNat_sub_ofNat_le {x : BitVec 64} {N : Nat} (h : N ≤ x.toNat) :
    (x - BitVec.ofNat 64 N).toNat = x.toNat - N := by
  have hN : N < 2 ^ 64 := lt_of_le_of_lt h x.isLt
  have e : (BitVec.ofNat 64 N).toNat = N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; exact h), e]

end

end ProverX64V3Clmul.Execute.SegRun.Top
