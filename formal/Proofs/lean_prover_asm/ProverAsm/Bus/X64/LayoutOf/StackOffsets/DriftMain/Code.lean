module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Spec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortsCode

/-!
# `driftsort_main`'s contract from the code of its sort

`driftsort_code_spec`: `driftsort_main` (`driftsort_spec`) with `drift::sort`'s contract in lazy
mode from its code and its callees' (`sorts_code_spec`, `Sc + 17888` bytes of stack): the six
functions placed, `memcpy`'s contract with `Sc ≥ 1280` bytes, `malloc`'s and `free`'s with `Sm`;
`Sc + 22048` bytes of stack, and `Sm + 4160`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

section
variable [Host] {rt : Runtime}

/-- **`driftsort_main`'s contract from the code**, the six functions placed, given `memcpy`'s,
`malloc`'s and `free`'s contracts. -/
theorem driftsort_code_spec {k kq kd k3 k4 km Sc Sm S : Nat}
    (hp : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code k)
    (hq : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code kq)
    (hd : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code kd)
    (h3 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k3)
    (h4 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k4)
    (hm : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code km)
    (hcpy : MemcpySpec Sc) (hSc : 1280 ≤ Sc) (hmal : MallocSpec rt Sm) (hfree : FreeSpec rt Sm)
    (hSm : Sm + 4160 ≤ S) (hS : Sc + 22048 ≤ S) : DriftsortSpec rt S :=
  driftsort_spec hp hmal hfree hSm (driftSortHole_of (fun rt => (sorts_code_spec (rt := rt) hq hd h3 h4 hm hcpy hSc).2.2
    (S - 4160) (by omega)) rt) (by omega)

end

end

#guard_axioms driftsort_code_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
