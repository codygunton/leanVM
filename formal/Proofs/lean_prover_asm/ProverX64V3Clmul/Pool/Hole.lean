module

public import Bridge.ProverAsm.Statement.Runtime.Basic
import ProverAsm.Runtime.Hole

/-!
# The pool trampolines leave the hole alone (x86-64)

`holeKept_of_eff`: a claim whose memory at the return is its effect outside the scratch stack,
the effect changing only mapped bytes, leaves the hole alone (`ClaimPost`'s `HoleKept`).
-/

namespace ProverX64V3Clmul.Pool

open NativeRustcX64

public section

/-- **A claim that writes only mapped bytes and its stack leaves the hole alone** (`ClaimPost`'s
`HoleKept`): memory at the return is the effect `E` outside the scratch stack, and `E` changes
only bytes `R` that are mapped. -/
theorem holeKept_of_eff {m m' : MachineData} {S : Nat} {E : DataMem} {R : BitVec 64 → Prop}
    (hst : StackOk m S) (hso : SameOutside E m'.dmem (ProverAsm.Runtime.scratch m S))
    (hE : SameOutside m.dmem E R) (hR : ∀ p, R p → (m.dmem.get? p).isSome) :
    ProverAsm.Runtime.HoleKept m m' :=
  ProverAsm.Runtime.HoleKept.of_sameOutside (R := fun p ↦ R p ∨ ProverAsm.Runtime.scratch m S p)
    (fun p hp ↦ (hso p fun h ↦ hp (.inr h)).trans (hE p fun h ↦ hp (.inl h)))
    fun p hp ↦ hp.elim (hR p) (hst.isSome_of_scratch (Nat.le_refl _))

end

end ProverX64V3Clmul.Pool
