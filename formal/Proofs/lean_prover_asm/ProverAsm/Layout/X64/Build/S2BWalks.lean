module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the walk check of its start

`c829P`'s walk ends, its every leaf an edge or a stop, with the leaves' check `f829` (`walkOkBG`). The other cuts' checks are in the `S2BWalks…`
modules.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `c829P`'s walk, with the scan's start's check `f829` (`walkOkBG`). -/
theorem w829P_ok : walkOkBG c829P tgt829 f829 = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
