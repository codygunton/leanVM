module

public import Bridge.ProverAsm.StatementX64.BinaryX64
import all ProverAsm.LinkedX64
import all ProverAsm.LinkedRelro

/-! # Three facts of the pinned spec that `LinkedX64` and `LinkedRelro` prove for themselves -/

namespace Wave0.LoadBind

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement.X64

public theorem head_label {f : String × Program} (hf : f ∈ proverFunctions) :
    ∃ x rest, f.2 = .label f.1 :: .instr x :: rest := head_of hf

public theorem spec_rodataSecs : proverX64ElfSpec.rodataSecs = proverRodata ++ proverRelroLocals := spec_rodata

public theorem spec_rodataAlign : proverX64ElfSpec.rodataAlign = ProverAsm.Statement.tableAlign := spec_align

end Wave0.LoadBind
