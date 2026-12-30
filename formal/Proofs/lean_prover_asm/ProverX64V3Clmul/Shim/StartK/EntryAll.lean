module

public import ProverX64V3Clmul.Shim.StartK.WalkD
public import ProverX64V3Clmul.Shim.StartK.CalleesDef

/-!
# `start`'s entry walk, phases A to E

`entryWalk`: `EntryWalk` (`Shim/StartK/Inv.lean`) from the phases' walks (`toC56`, `phaseC`, `phaseD`, `stepE65`, `stepKR`,
`r67Walk`).

**Open**: `StartCallees`, whose field `randomState` (`RandomStateSpec`) only `stepE65` uses, and a callee stack of at least
`88` bytes.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

public section

/-- **Phases A to E**: `EntryWalk` from the contracts of `start`'s callees. -/
theorem entryWalk [Host] {c : SC} (h : SHyp c) (hp : Placed code c.k)
    (hl : Kraken.label! startLabel = Host.addrOf c.k) (C : StartCallees c.rt c.S c.H c.SM c.tb) (hS : 88 ≤ c.S) :
    EntryWalk c := by
  intro kG kM kO kN
  rw [hl]
  exact toC56 h hp C.finishGrow C.fromUtf8 hS (phaseC h hp C.vecOp C.decodeOpAt hS kN kO
    (phaseD h hp kO (stepE65 h hp C.randomState (stepKR h hp kG (r67Walk h hp C.rehash kM kG)))))

end

#guard_axioms entryWalk

end ProverX64V3Clmul.Shim.StartK
