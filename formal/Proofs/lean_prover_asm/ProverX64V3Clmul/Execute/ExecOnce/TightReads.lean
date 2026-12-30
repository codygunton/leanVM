module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanSrc
import ProverAsm.Heavy

/-!
# The shared reads of a walk, and nothing more (x86-64)

`eoReadsOf`, the shared reads of `execute_once`'s calls, has all the bytes of the caller's blocks. `TightReads` has only the bytes that the plan, the streams' names and the
witness's entries take in memory. A valid input bounds their number, so no name among them is long.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- **The bytes that the walks read of the plan at `pl`**, of the program `cp` with the hints' streams `ids`, of the streams' names `nr` and of the witness's entries `er`. -/
def TightReads (d : DataMem) (pl : BitVec 64) (cp : Compiled) (ids : List Nat) (ph : PlanHdr) (nr er : List Region) (p : BitVec 64) : Prop :=
  InRange (pl + 8#64) 72 p ∨ InRange ph.atp (4 * cp.prog.size) p ∨ InRange ph.lists (32 * cp.hints.length) p ∨
    (∃ j, ∃ hj : j < cp.hints.length, ∃ i, ∃ hi : i < cp.hints[j].2.length, InRange (ph.lhp j + BitVec.ofNat 64 (40 * i)) 40 p ∨
      hintRefs d (ph.lhp j + BitVec.ofNat 64 (40 * i)) cp.hints[j].2[i] p) ∨
    InRange ph.streams (4 * ids.length) p ∨ InRange (ph.program + 8#64) 16 p ∨ InRange ph.ops (48 * cp.prog.size) p ∨ SegWalk.sitesFoot d ph.program p ∨
    InRegions nr p ∨ InRegions er p

end

end ProverX64V3Clmul.Execute.ExecOnce
