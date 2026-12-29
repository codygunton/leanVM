module

public import ProverX64V3Clmul.Execute.SegRun.Args.SpecAbort
public import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Reserve

/-!
# `Prediction::args` meets `ArgsSpecAbort` on the runtime's contracts (x86-64)

`args_spec_abort_of_lone`: the placed `Prediction::args`, the placed seeds' `reserve_rehash` and the placed `AllocGlobal` code, on the C library's contracts
(`LoneLib`), give `ArgsSpecAbort`. No contract of `reserve_rehash` is assumed.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionArgs (code)

public section

variable [Host]

/-- **`Prediction::args` meets its contract** from the placed code of both functions and the runtime's contracts. -/
theorem args_spec_abort_of_lone {k k' k'' : Nat} {rt : Runtime} {S : Nat} {tb : BitVec 64}
    (hp : NativeRustcX64.Placed code k) (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Execute.ExecuteCellClosure0.code k')
    (hpc' : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal.code k'')
    (L : LoneLib rt tb) (hS : rt.budget + 176 ≤ S) : ArgsSpecAbort rt S :=
  args_spec_abort hp (Seeds.seedsReserve_spec hpr hpc' L hS)

#guard_axioms args_spec_abort_of_lone

end

end ProverX64V3Clmul.Execute.SegRun.Args
