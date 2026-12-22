module

public import ProverAsm.Witness.X64.Transpose.Stage
public import ProverAsm.Witness.X64.Tramp.Interfaces

/-!
# The slice's transpose's setting

`block`'s first loop in `run`'s trampoline (`SliceSpec`) transposes, `transpose64` inlined, in the
trampoline's frame: its code, its frame of 1312 bytes, its constants `runTables` (`runT`).
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open ProverAsm.Witness.X64.Transpose

@[expose] public section

/-- **The slice's transpose's setting.** -/
def runT : Setting where
  code := runCode
  frameSize := frameBytes
  tables := runTables

end

end ProverAsm.Witness.X64.Tramp.Slice
