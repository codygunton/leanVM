module

public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverAsm.Runtime.X64.At2But
public import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import ProverAsm.Runtime.X64.PlacedBut

/-!
# The launch in `segments::run`, as the end of a stretch (x86-64)

2006 is the store at the launch of the segment workers. The directives from which the code comes to it with no cut between (`FenceAt`): a walk that starts elsewhere finds the same leaves where this instruction is data. So the theorems of the way to the launch ask `segments::run` placed but for 2006
(`PlacedBut`), and hold at the host with data there. `segments::run` has no indirect jump.

2131 is the first instruction after the dispatch of the segment workers. `near2131` is the same list for it: the walks of the dispatch ask `segments::run` placed but for 2131.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)

@[expose] public section

theorem code_noInd : code.all noInd = true := by heavy_decide

/-- From here a path comes to 2006 with no cut at all. This list serves each walk that starts elsewhere. -/
def near2006 : List Nat := List.range' 1960 24 ++ List.range' 1988 19

theorem near2006_ok : fenceOk 2006 code jumpTargets [] near2006 = true := by heavy_decide

instance (priority := low) fence2006 {cuts : List Nat} : FenceAt 2006 code jumpTargets cuts := FenceAt.all ⟨near2006, near2006_ok, code_noInd⟩

/-- From here a path comes to 2131 with no cut at all. -/
def near2131 : List Nat := 2023 :: List.range' 2066 66 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4

/-- `near2131` serves the jumps `jt` and the cuts `cuts`, by one check. -/
@[instance_reducible] def fence2131On {jt : List (Nat × Nat)} {cuts : List Nat} (h : fenceOk 2131 code jt cuts near2131 = true) : FenceAt 2131 code jt cuts := ⟨near2131, h, code_noInd⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
