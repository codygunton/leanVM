module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Ratio
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafSourceGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafSourceGrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import ProverX64V3Clmul.Field.Inv
import ProverAsm.Heavy

/-!
# `segments::run`'s serial part (x86-64): `predict`'s callees

The two contracts that `predict_step` takes, from the callees' code: `args_grow_one` (the arguments' `grow_one`, from
its `finish_grow`'s contract) and `inv_callee` (`F64::inv`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverX64V3Clmul.Runtime (GrowOneAbortFor grow_one_abort)

set_option Elab.async false

public section

sym_walk argWE := run ProverX64V3Clmul.Bus.LeafSourceGrowOne.code
    (jumpTable ProverX64V3Clmul.Bus.LeafSourceGrowOne.code) [] (ProverAsm.Runtime.X64.GrowOne.entry 16).i (ProverAsm.Runtime.X64.GrowOne.entry 16).S

sym_walk argWP := run ProverX64V3Clmul.Bus.LeafSourceGrowOne.code
    (jumpTable ProverX64V3Clmul.Bus.LeafSourceGrowOne.code) [] (ProverAsm.Runtime.X64.GrowOne.post 16).i (ProverAsm.Runtime.X64.GrowOne.post 16).S

/-- **The arguments' `grow_one`**, from its `finish_grow`'s contract. -/
theorem args_grow_one [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.LeafSourceGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 48) (hS : Sf + 48 ≤ S) :
    GrowOneAbortFor argGrowOneSym 48 8 rt S :=
  grow_one_abort hp rfl (argWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 48) 16]))
    (argWP.trans rfl) hfg hS (by decide) (by decide) (by decide) (by decide)

/-- **`F64::inv`**, `frobenius` placed too. -/
theorem inv_callee [Host] {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Field.F64Inv.code k)
    (hpF : NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kf) :
    Spec (Kraken.Labels.label! invSym) Field.Inv.InvPre Field.Inv.InvPost :=
  Field.Inv.inv_spec hp hpF

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.args_grow_one
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.inv_callee
