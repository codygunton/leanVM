import ProverAsm.Wave0.Cert.Parts

/-! # The kinds of the relocations -/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host


-- Closed for the elaborator, which shall not evaluate the image or the literals. The kernel is not affected.
attribute [local irreducible] imgTree wave0 r0 st0 dy0 sy0 dy0K rl0 rt0 labels0 ext0 P.scanRipJmpsAux P.decodeX64Instr

#kernel_true rel_kinds : elf0.relas.all fun r =>
  r.rType == R_X86_64_RELATIVE || r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT
#kernel_true rel_count : Nat.beq elf0.relas.length 1681 &&
  Nat.beq (elf0.relas.filter fun r => r.rType == R_X86_64_RELATIVE).length 1606

/-- **No copy relocation, no thread-local one**: the three kinds of the file. -/
theorem relocs_kinds : ∀ r ∈ elf0.relas,
    r.rType = R_X86_64_RELATIVE ∨ r.rType = R_X86_64_GLOB_DAT ∨ r.rType = R_X86_64_JUMP_SLOT := by
  intro r hr
  have h := List.all_eq_true.mp rel_kinds r hr
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact .inl (eq_of_beq h)
  · exact .inr (.inl (eq_of_beq h))
  · exact .inr (.inr (eq_of_beq h))


end

end Wave0.Cert
