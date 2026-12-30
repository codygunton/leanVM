import Elf.X64.SharedTablesOn

open NativeRustcX64.BinaryBridge

#print axioms X64ElfLayout.sortedSections_share
#print axioms X64ElfLayout.structuralOk_share
#print axioms verifyX64Elf_share_eq
#print axioms verifyX64Elf_share
