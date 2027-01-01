module

public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Runtime.X64.PlacedBut
public import ProverAsm.Heavy

/-!
# The ends of two stretches of `prove_execution`, for walks (x86-64)

For each of 2010 (the instruction at 2009, which is a label) and 2656: the directives from which the code comes to it with no cut at all (`near2009`, `near2656`). One check for each (`FenceAt`) serves all walks of the build that start elsewhere. `prove_execution` has no indirect jump.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

theorem code_noInd : code.all noInd = true := by decide +kernel

/-- The directives before 2010, from which a path comes to it. -/
@[expose] def near2009 : List Nat := List.range' 1934 65 ++ List.range' 2009 2 ++ List.range' 7081 4 ++ List.range' 7087 4 ++ List.range' 7109 4 ++ List.range' 7121 5 ++ List.range' 7264 5 ++ List.range' 7272 5

/-- The directives before 2656, from which a path comes to it. -/
@[expose] def near2656 : List Nat := List.range' 2632 5 ++ List.range' 2643 5 ++ List.range' 2650 3 ++ List.range' 2655 2

theorem near2009_ok : fenceOk 2010 code jt [] near2009 = true := by decide +kernel

theorem near2656_ok : fenceOk 2656 code jt [] near2656 = true := by decide +kernel

instance (priority := low) fence2009 {cuts : List Nat} : FenceAt 2010 code jt cuts := FenceAt.all ⟨near2009, near2009_ok, code_noInd⟩

instance (priority := low) fence2656 {cuts : List Nat} : FenceAt 2656 code jt cuts := FenceAt.all ⟨near2656, near2656_ok, code_noInd⟩

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.near2009_ok
#guard_axioms ProverAsm.Layout.X64.Build.near2656_ok
#guard_axioms ProverAsm.Layout.X64.Build.code_noInd
