module

public import ProverAsm.Runtime.LibcWitness.Host
public meta import ProverAsm.Runtime.LibcWitness.Image
public meta import ProverAsm.Runtime.LibcWitness.Host

/-!
# The image of the witness host, by its labels

Where the loader puts what the setups read (`Image.lean`). A module of its own: the kernel's checks take memory.
-/

public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

/-- The image's labels are where `imgMap` has them. -/
theorem host_img {r : Label × Nat} (hr : r ∈ imgMap) : addrOf r.1 = BitVec.ofNat 64 r.2 := by
  have h : ∀ i < imgMap.length, spec.rodataSecs[22 + i]?.map (·.1) = imgMap[i]?.map (·.1) ∧
      some (lay.rodataAddrs.getD (22 + i) 0) = imgMap[i]?.map (·.2) := by decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨h1, h2⟩ := h i hi
  rw [List.getElem?_eq_getElem hi, Option.map_some] at h1 h2
  obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  rw [← e, host_sec _ hl, Option.some.inj h2]

/-- A GOT slot is where the layout has it. -/
theorem host_slot {l : Label} {a : Nat} (h : lay.lookupGot l = some a) : gotAddr l = BitVec.ofNat 64 a :=
  congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 l a h)

end ProverAsm.Runtime.LibcWitness

end
