module

public import ProverAsm.Runtime.ClaimAlloc

/-!
# Part of `ClaimAlloc` (x86-64)

Declarations of `ProverAsm.Runtime.ClaimAlloc`:
`refl`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem Ran.refl {S : Nat} {W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} (d : DataMem) : Ran S W m bs d d :=
  ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩

end

end ProverAsm.Runtime
