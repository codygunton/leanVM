module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts

/-!
# Part of `DeltaCuts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts`:
`deltaCuts`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The cuts of the deltas. -/
def deltaCuts : List Nat := [2714, 2716, 2717, 2722, 2726, 2729, 2741, 2758, 2767, 4339, 5094]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
