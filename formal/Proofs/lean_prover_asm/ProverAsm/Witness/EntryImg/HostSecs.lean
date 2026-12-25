module

public import ProverAsm.Witness.EntryImg.HostLayout
public import Elf.X64.Linear

/-!
# The joint witness: the host's sections, checked by the kernel

`structuralOk_of_linear`'s conditions on the sections, for `Host.lean`'s `jlay_structuralOk`.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

theorem jlay_flatLen : (flattenDirSizes (jlay.sortedSections jspec)).length ≤ 1048576 := by
  decide +kernel

/-- Each section's directives take its bytes, and the sections lie in order, apart. -/
theorem jlay_linearSecs : linearSecsOk (jlay.sortedSections jspec) = true := by
  decide +kernel

end ProverAsm.Witness.EntryImg

end
