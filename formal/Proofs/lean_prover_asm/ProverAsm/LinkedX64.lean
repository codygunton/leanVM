module

public import Bridge.ProverAsm.StatementX64.BinaryX64

/-!
# The linked-ELF statement from the end statements

`allPlaced_of_verify`: a layout that `verifyX64Elf` accepts against `proverX64ElfSpec` gives a host
that places every ingested function (`AllPlaced`), from `verifyX64Elf_layout`. `linked_of`: the
end statements give `LinkedElfTheorems`.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 NativeRustcX64.BinaryBridge

public section

/-- **An accepted layout places every ingested function.** -/
theorem allPlaced_of_verify {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ()) :
    @AllPlaced (mkX64Host proverX64ElfSpec lay (verifyX64Elf_structuralOk hok)) := by
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact (verifyX64Elf_layout _ elfBytes lay hok).1 i hi

/-- **The linked-ELF statement from the end statements.** -/
theorem linked_of {S Sw frames : Nat} (hth : Theorems S Sw frames) : LinkedElfTheorems S Sw frames := by
  intro elfBytes lay hok
  letI : Host := mkX64Host proverX64ElfSpec lay (verifyX64Elf_structuralOk hok)
  have hP : AllPlaced := allPlaced_of_verify hok
  refine ⟨?_, ?_, ?_, hth.proveCorrect hP, hth.executeCorrect hP⟩
  · -- Unifying `proverX64ElfSpec.rodataSecs` with `proverRodata` unfolds `proverRodata` (the higher
    -- definition) past the recursion limit; `simp` reduces the projection instead.
    have hr : proverX64ElfSpec.rodataSecs = proverRodata := by simp only [proverX64ElfSpec]
    have h := (verifyX64Elf_layout proverX64ElfSpec elfBytes lay hok).2.1
    rw [hr] at h
    exact h
  · exact verifyX64Elf_relro proverX64ElfSpec elfBytes lay hok
  · exact verifyX64Elf_data proverX64ElfSpec elfBytes lay hok

end

end ProverAsm.Statement.X64
