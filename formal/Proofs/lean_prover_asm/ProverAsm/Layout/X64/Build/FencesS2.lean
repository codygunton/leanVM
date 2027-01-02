module

public import ProverAsm.Layout.X64.Build.Fences
public import ProverAsm.Layout.X64.Build.S2BCuts
import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import ProverAsm.Layout.X64.Build.Cuts
public meta import ProverAsm.Layout.X64.Build.Fences
public meta import ProverAsm.Layout.X64.Build.S2ACuts
public meta import ProverAsm.Layout.X64.Build.S2BCuts

/-!
# The end at 1856 for the walks of S2 (x86-64)

The walks of the stacked values' tables (`cutsS2`) and of the sections' placement (`cutsB`) start where a path to 1856 goes, and end at a cut before it. Each list has its own check.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

/-- The directives before 1856, from which a path comes to it with no cut of `cutsS2` between. -/
@[expose] def near1856S2 : List Nat := List.range' 829 20 ++ List.range' 853 25 ++ List.range' 883 28 ++ List.range' 916 119 ++ List.range' 1038 28 ++ List.range' 1108 63 ++ List.range' 1175 42 ++ List.range' 1226 1 ++ List.range' 1408 49 ++ List.range' 1467 1 ++ List.range' 1509 4 ++ List.range' 1515 4 ++ List.range' 1537 4 ++ List.range' 1549 273 ++ List.range' 1829 28 ++ List.range' 7248 5 ++ List.range' 7256 5 ++ List.range' 7873 1

theorem near1856S2_ok : fenceOk 1856 code jt cutsS2 near1856S2 = true := by heavy_decide

/-- The directives before 1856, from which a path comes to it with no cut of `cutsB` between. -/
@[expose] def near1856B : List Nat := List.range' 1038 28 ++ List.range' 1108 63 ++ List.range' 1175 42 ++ List.range' 1226 1 ++ List.range' 1467 1 ++ List.range' 1509 4 ++ List.range' 1515 4 ++ List.range' 1537 4 ++ List.range' 1549 273 ++ List.range' 1829 28 ++ List.range' 7248 5 ++ List.range' 7256 5

theorem near1856B_ok : fenceOk 1856 code jt cutsB near1856B = true := by heavy_decide

instance fenceS2 : FenceAt 1856 code jt cutsS2 := ⟨near1856S2, near1856S2_ok, code_noInd⟩

instance fenceB : FenceAt 1856 code jt cutsB := ⟨near1856B, near1856B_ok, code_noInd⟩

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.near1856S2_ok
#guard_axioms ProverAsm.Layout.X64.Build.near1856B_ok
