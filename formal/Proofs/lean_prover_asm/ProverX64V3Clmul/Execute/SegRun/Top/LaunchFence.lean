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

end

end ProverX64V3Clmul.Execute.SegRun.Top
