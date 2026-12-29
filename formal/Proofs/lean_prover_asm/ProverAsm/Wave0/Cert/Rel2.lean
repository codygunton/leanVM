import ProverAsm.Wave0.Cert.RelDef

/-!
# The relocated tables 80 to 119 (depends on the pinned lists)
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

#rel_chunks 8 10
#rel_chunks 10 12

end

end Wave0.Cert
