module

public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# The contract of the witness's drop glue, with the hole left alone

`WitnessVecDropSpecH` is `WitnessVecDropSpec` of `Shim/Start/Callees.lean` with `HoleKept` at the return. `GlueSpecH.glue` gives that contract back.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverAsm.Runtime
open ProverX64V3Clmul.DropGlue (GlueSpecH)
open ProverX64V3Clmul.Shim.Start (WitnessVecOk witnessVecFree witnessVecReads)

@[expose] public section

variable [Host]

/-- `WitnessVecDropSpec` with the hole left alone (`GlueSpecH`). -/
def WitnessVecDropSpecH := GlueSpecH ProverX64V3Clmul.Field.Gf264x3F192Vec4.entryLabel 24
  WitnessVecOk witnessVecFree witnessVecReads

end

end ProverX64V3Clmul.Shim.StartK
