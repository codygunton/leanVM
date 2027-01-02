module

public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Runtime.X64.PlacedBut
public import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import ProverAsm.Layout.X64.Build.Cuts
public meta import ProverAsm.Runtime.X64.PlacedBut

/-!
# The ends of three stretches of `prove_execution`, for walks (x86-64)

For each of 1856, 2010 (the instruction at 2009, which is a label) and 2656: the directives from which the code comes to it with no cut at all (`near1856`, `near2009`, `near2656`). One check for each (`FenceAt`) serves all walks of the build that start elsewhere. The walks of the last part before 1856 start in `near1856`; their cut lists have their own checks (`FencesS2`, `FencesTail`). `prove_execution` has no indirect jump.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

theorem code_noInd : code.all noInd = true := by heavy_decide

/-- The directives before 1856, from which a path comes to it with no cut between. -/
@[expose] def near1856 : List Nat := List.range' 824 25 ++ List.range' 853 25 ++ List.range' 883 28 ++ List.range' 916 119 ++ List.range' 1038 28 ++ List.range' 1108 63 ++ List.range' 1175 42 ++ List.range' 1226 1 ++ List.range' 1408 49 ++ List.range' 1467 1 ++ List.range' 1509 4 ++ List.range' 1515 4 ++ List.range' 1537 4 ++ List.range' 1549 273 ++ List.range' 1829 28 ++ List.range' 7248 5 ++ List.range' 7256 5 ++ List.range' 7873 1

theorem near1856_ok : fenceOk 1856 code jt [] near1856 = true := by heavy_decide

instance (priority := low) fence1856 {cuts : List Nat} : FenceAt 1856 code jt cuts := FenceAt.all ⟨near1856, near1856_ok, code_noInd⟩

/-- The directives before 2010, from which a path comes to it. -/
@[expose] def near2009 : List Nat := List.range' 1934 65 ++ List.range' 2009 2 ++ List.range' 7081 4 ++ List.range' 7087 4 ++ List.range' 7109 4 ++ List.range' 7121 5 ++ List.range' 7264 5 ++ List.range' 7272 5

/-- The directives before 2656, from which a path comes to it. -/
@[expose] def near2656 : List Nat := List.range' 2632 5 ++ List.range' 2643 5 ++ List.range' 2650 3 ++ List.range' 2655 2

theorem near2009_ok : fenceOk 2010 code jt [] near2009 = true := by heavy_decide

theorem near2656_ok : fenceOk 2656 code jt [] near2656 = true := by heavy_decide

instance (priority := low) fence2009 {cuts : List Nat} : FenceAt 2010 code jt cuts := FenceAt.all ⟨near2009, near2009_ok, code_noInd⟩

instance (priority := low) fence2656 {cuts : List Nat} : FenceAt 2656 code jt cuts := FenceAt.all ⟨near2656, near2656_ok, code_noInd⟩

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.near2009_ok
#guard_axioms ProverAsm.Layout.X64.Build.near2656_ok
#guard_axioms ProverAsm.Layout.X64.Build.code_noInd
#guard_axioms ProverAsm.Layout.X64.Build.near1856_ok
