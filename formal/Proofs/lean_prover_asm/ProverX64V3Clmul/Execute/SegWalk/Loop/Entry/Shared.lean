module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.State

/-!
# The shared data that `walk::<Segment>` reads: their places (x86-64)

`lpOf` is where a pc's list of hints lies, `gpowRegions` the g-power table's regions.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (PlanHdr PlanAt)

@[expose] public section

/-- **Each pc's hint list's pointers in the layout `ph`**: the hints (`ph.lhp`) and their streams'
indices (`streams + 4 first`) of the list `at[pc] - 1`. -/
def lpOf (ph : PlanHdr) (pc : Nat) : BitVec 64 × BitVec 64 :=
  (ph.lhp (ph.atv pc - 1), ph.streams + BitVec.ofNat 64 (4 * ph.lfirst (ph.atv pc - 1)))

/-- The g-power table's regions: its header, its blocks. -/
def gpowRegions (ga : BitVec 64) (gh : GPowHdr) (g : GPow) : List Region :=
  (ga, gpowBytes) :: gh.blocks g

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
