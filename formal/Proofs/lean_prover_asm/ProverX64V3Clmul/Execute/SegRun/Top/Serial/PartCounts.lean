module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.End
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PartPredict
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PartSteps
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PartTwo
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.SerialJoin

/-!
# `segments::run`'s serial part (x86-64): its four parts

- `part_counts`: `A2.checks_ready` from `Face1123` at iteration `3` (1123) to `Face1873` (1873);
- `JoinLib`: the callees' contracts of the serial part; `parts_of`: `Parts` from them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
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

public section

variable [Host] {c : Ctx} {s : WalkState GPow} {st : MachineState}

/-- **The checked iterations, `reserve` and `grow_to`.** -/
theorem part_counts (G : Lib c) (L : A2.A2Lib c) (hz : ProverAsm.Model.Segments.SizesBy s) (hd : Dispatches c s) (h : Face1123 c s 3 st) : Reach (Face1873 c s) st := by
  obtain ⟨t, u, p, n, es', bl, own, σ, tb, h⟩ := h
  exact A2.checks_ready G L hz hd h

/-- **The four parts of the serial pass.** -/
theorem parts_of (J : JoinLib c) : Parts c where
  two := part_two J.lib
  steps := part_steps J.lib J.reserve
  predict := part_predict J.lib J.push J.inv
  counts := part_counts J.lib J.counts

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.parts_of
