module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Whir.EqualBlocksClosure0Closure0
public import Bridge.ProverX64V3Clmul.Code.Whir.EqualBlocksClosure0Shim
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public import Elf.X64.Frame
import ProverAsm.Heavy

/-!
# The callers of `bcmp` do not write the direction flag

Eight of the ingested functions call `bcmp`. None of them has a `cld` or `std` (`bcmpCallers_noDf`). So the flag at each
call of `bcmp` is the flag at the function's entry, if each function called before it returns with the flag clear.

**This is not yet a proof at the call sites**: no proof of the package runs through one of them. Each proof that does
must give the flag there, as at a call of `memcpy`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

/-- The ingested functions that call `bcmp`. -/
@[expose] public def bcmpCallers : List (List Directive) :=
  [ProverX64V3Clmul.Prove.CpuProveExecution.code,
    ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code,
    ProverX64V3Clmul.Execute.ExecutePlanNext.code,
    ProverX64V3Clmul.Execute.SegmentsRun.code,
    ProverX64V3Clmul.Pool.TopologyPerfCores.code,
    ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code,
    ProverX64V3Clmul.Whir.EqualBlocksClosure0Closure0.code,
    ProverX64V3Clmul.Whir.EqualBlocksClosure0Shim.code]

/-- **None of them has a `cld` or `std`.** -/
public theorem bcmpCallers_noDf : ∀ F ∈ bcmpCallers, F.all noDf = true := by decide +kernel

#guard_axioms bcmpCallers_noDf

end ProverAsm.Runtime
