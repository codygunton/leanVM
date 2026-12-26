module

public import ProverAsm.Commit.X64.StandardSpec
public import ProverX64V3Clmul.Field.Inv
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `standard`'s contract from the placed code and the runtime's contracts

`standard_spec` takes its callees' contracts as hypotheses. `standard_spec_placed` takes `malloc`'s, `memcpy`'s,
`memset`'s and `free`'s from the runtime's `Contracts` (the field `Statement.Commit.X64.Theorems.standard` has them; a
caller with `RuntimeContracts` passes its first part), each raised to the callees' budget, and `F64::inv`'s from its
placed code and `frobenius`'s (`inv_spec`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Commit.X64 ProverX64V3Clmul.Field.Inv

public section

/-- **`standard`'s contract** on the placed code of `standard` (`k`), `F64::inv` (`ki`) and `frobenius` (`kF`), under
the runtime's contracts at the budget `S0`: `S` holds `standard`'s `6648` bytes above `S0` and above `F64::inv`'s
stack. -/
theorem standard_spec_placed [Host] {k ki kF : Nat}
    (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code k)
    (hpi : Placed ProverX64V3Clmul.Field.F64Inv.code ki)
    (hpF : Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kF)
    {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}
    (hC : Contracts rt S0 tb cell off) (hS0 : 6648 + S0 ≤ S) (hSi : 6648 + invStack ≤ S) :
    StandardSpec rt S := by
  have h0 : S0 ≤ max S0 invStack := Nat.le_max_left _ _
  obtain ⟨-, -, hmc, -, hms, -, hmal, -, -, -, hfree, -⟩ := hC
  exact standard_spec hp (Sc := max S0 invStack) (by omega) (Nat.le_max_right _ _) (hmal.up h0) (hmc.up h0)
    (hms.up h0) (inv_spec hpi hpF) (hfree.up (by omega))

end

#guard_axioms standard_spec_placed

end ProverAsm.Commit.X64.Standard
