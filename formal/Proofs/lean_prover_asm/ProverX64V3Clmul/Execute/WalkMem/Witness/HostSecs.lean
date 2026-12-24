module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.HostLayout

/-!
# The witness layout's sections, checked by the kernel

`structuralOk_of_linear`'s bound on the directives' count (`lay_flatLen`) and its walk of each
section's directives and sizes (`lay_linearSecs`), for `Host`'s `lay_structuralOk`. The labels'
check is `HostLabels`'s, in a module of its own.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open Kraken NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

/-- The layout's directives are at most `2^16`. -/
theorem lay_flatLen : (flattenDirSizes (lay.sortedSections spec)).length ≤ 65536 := by
  decide +kernel

/-- Each section's directives take its bytes, and the sections lie in order, apart. -/
theorem lay_linearSecs : linearSecsOk (lay.sortedSections spec) = true := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
