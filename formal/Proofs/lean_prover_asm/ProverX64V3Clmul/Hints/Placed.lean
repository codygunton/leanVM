module

public import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02
public import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64GrowOne
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import Bridge.Elf.X64.Basic

/-!
# The g-power table's functions are placed

`HintsPlaced`: the code of `GPow`'s and `Index`'s functions, of `bounded_dlog` with `TABLE`'s initializer, and of
what they call in the program. A part of the image's placement.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64

@[expose] public section

/-- **The code of the g-power table** is in the program. -/
structure HintsPlaced [Host] : Prop where
  insert : ∃ k, Placed ProverX64V3Clmul.Execute.IndexInsert.code k
  indexNew : ∃ k, Placed ProverX64V3Clmul.Execute.IndexNew.code k
  gpowNew : ∃ k, Placed ProverX64V3Clmul.Execute.GPowNew.code k
  extend : ∃ k, Placed ProverX64V3Clmul.Execute.GPowExtend.code k
  find : ∃ k, Placed ProverX64V3Clmul.Execute.GPowFind.code k
  logMiss : ∃ k, Placed ProverX64V3Clmul.Execute.GPowLogMiss.code k
  dlog : ∃ k, Placed ProverX64V3Clmul.Execute.HintsBoundedDlog.code k
  tableInit : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowClosure0.code k
  tableClosure : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowClosure02.code k
  inv : ∃ k, Placed ProverX64V3Clmul.Field.F64Inv.code k
  frobenius : ∃ k, Placed ProverX64V3Clmul.Field.Gf264Frobenius.code k
  growOne : ∃ k, Placed ProverX64V3Clmul.Field.Gf264F64GrowOne.code k
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code k

end

end ProverX64V3Clmul.Hints
