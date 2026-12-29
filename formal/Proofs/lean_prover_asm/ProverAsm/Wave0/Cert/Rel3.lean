import ProverAsm.Wave0.Cert.RelDef

/-!
# The relocated tables 120 to 157 (depends on the pinned lists)
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

#rel_chunks 12 14
#rel_chunks 14 16

end

end Wave0.Cert
