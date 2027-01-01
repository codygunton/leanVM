module

public import ProverAsm.Layout.X64.Build.Fences
public import ProverAsm.Layout.X64.Build.S3.Cuts

/-!
# The end at 1856 for the walks of D2 and S3 (x86-64)

The walks of the pad tail (`cutsD2`) and of the steps' lanes (`cuts3`) start where a path to 1856 goes, and end at a cut before it or at 1856 itself. Each list has its own check.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

/-- The directives before 1856, from which a path comes to it with no cut of `cutsD2` between. -/
@[expose] def near1856D2 : List Nat := List.range' 1552 270 ++ List.range' 1829 28

theorem near1856D2_ok : fenceOk 1856 code jt D2.cutsD2 near1856D2 = true := by decide +kernel

/-- The directives before 1856, from which a path comes to it with no cut of `cuts3` between. -/
@[expose] def near1856S3 : List Nat := List.range' 1856 1

theorem near1856S3_ok : fenceOk 1856 code jt S3.cuts3 near1856S3 = true := by decide +kernel

instance fenceD2 : FenceAt 1856 code jt D2.cutsD2 := ⟨near1856D2, near1856D2_ok, code_noInd⟩

instance fenceS3 : FenceAt 1856 code jt S3.cuts3 := ⟨near1856S3, near1856S3_ok, code_noInd⟩

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.near1856D2_ok
#guard_axioms ProverAsm.Layout.X64.Build.near1856S3_ok
