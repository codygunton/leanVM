module

public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.OnceOwner
import ProverAsm.Heavy

/-!
# What the atomic step at the end of a segment keeps

`atomicAt_word`: the atomic step that ends a segment writes only one of the words that it may access.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

section
variable [Host] {st : MachineState} {P : MachineState → Prop}

/-- **The atomic step at the end of a segment** writes only one of the words `L`. -/
theorem atomicAt_word {L : List (BitVec 64 × Nat)} (ha : AtomicAt Host.exe L st) (h : _root_.step1 Host.exe st P) :
    ∃ x ∈ L, _root_.step1 Host.exe st fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem (InRange x.1 x.2) := by
  obtain ⟨k, i, sz, hk, hsz, hpc, x, hx, hf⟩ := ha
  exact ⟨x, hx, atomicAt_writes ⟨k, i, sz, hk, hsz, hpc, x, List.mem_singleton_self _, hf⟩ h⟩

end

end

#guard_axioms atomicAt_word

end ProverAsm.Runtime
