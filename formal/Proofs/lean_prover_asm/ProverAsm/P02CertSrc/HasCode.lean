module

public import ProverAsm.Runtime.X64.LoadedLayout

/-! # The sections that have an instruction -/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64

@[expose] public section

/-- The section has an instruction (the sections of the layout without one need no code). -/
def hasCode (s : FlatSec Instr ConstExpr) : Bool :=
  s.prog.any fun
    | .instr _ => true
    | _ => false

end

end ProverAsm.P02CertSrc
