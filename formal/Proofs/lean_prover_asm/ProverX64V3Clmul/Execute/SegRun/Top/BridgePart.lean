module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write

/-!
# Part of `Bridge` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Bridge`:
`toNat_sub2448_mod16`, `toNat_add_mod16`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64}

omit [Host] in
/-- `x + o` modulo `16`, from `x` modulo `16`. -/
theorem toNat_add_mod16 {x : BitVec 64} {a o : Nat} (hx : x.toNat % 16 = a) (ho : o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat % 16 = (a + o) % 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod, hx, Nat.add_mod_mod]

omit [Host] in
/-- `x - 2448` modulo `16`, from `x` modulo `16`. -/
theorem toNat_sub2448_mod16 {x : BitVec 64} (hx : x.toNat % 16 = 8) :
    (x - BitVec.ofNat 64 2448).toNat % 16 = 8 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64),
    Nat.add_mod, hx]

end

end ProverX64V3Clmul.Execute.SegRun.Top
