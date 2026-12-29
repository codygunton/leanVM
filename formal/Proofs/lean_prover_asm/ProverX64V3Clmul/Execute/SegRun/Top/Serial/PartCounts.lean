module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Ratio
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Grow
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.End

/-!
# `segments::run`'s serial part (x86-64): its callees

`JoinLib`: the callees' contracts of the serial part.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (argGrowOneSym invSym)

@[expose] public section

/-- **What the serial part takes of its callees**, each with the narrow stop. `reserve` is `reserveAbort_of`, `push` is `args_grow_one`, `inv` is `inv_callee`. -/
structure JoinLib [Host] (c : Ctx) : Prop where
  lib : Lib c
  counts : A2.A2Lib c
  reserve : ReserveAbort c.rt (c.S + walkFrame)
  push : GrowOneAbortFor argGrowOneSym 48 8 c.rt (c.S + walkFrame)
  inv : Spec (Kraken.Labels.label! invSym) Field.Inv.InvPre Field.Inv.InvPost

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
