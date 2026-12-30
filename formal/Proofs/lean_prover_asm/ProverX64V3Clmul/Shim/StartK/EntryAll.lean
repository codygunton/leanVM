module

public import ProverX64V3Clmul.Shim.StartK.WalkD
public import ProverX64V3Clmul.Shim.StartK.CalleesDef

/-!
# `start`'s entry walk, phases A to E

`entryWalkOr`: `EntryWalkOr E` (`Shim/StartK/OrStop.lean`), where `E` has the stops of `RandomState::new`, from the phases' walks (`toC56`,
`phaseC`, `phaseD`, `stepE65Or`, `stepKR`, `r67Walk`). `entryWalk`: `EntryWalk` (`Shim/StartK/Inv.lean`), the case with no stop.

**Open**: `StartCallees`, whose field `randomState` (`RandomStateSpec`) only `stepE65Or` uses, and a callee stack of at least
`88` bytes.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

public section

/-- **Phases A to E, with the stops `E` of `RandomState::new`**, from the contracts of `start`'s callees. -/
theorem entryWalkOr [Host] {c : SC} (h : SHyp c) (hp : Placed code c.k)
    (hl : Kraken.label! startLabel = Host.addrOf c.k) (C : StartCalleesCore c.rt c.S c.H) {E : MachineState → Prop}
    (hks : RandomStateFrom E c.rt c.S c.SM c.tb c.m0.dmem) (hS : 88 ≤ c.S) : EntryWalkOr E c := by
  intro kG kM kO kN
  have up : ∀ {A P}, Ends c A P → ∀ g s, AtS c A P g s → Eventually (step1 Host.exe) (fun st ↦ Final c st ∨ E st) s :=
    fun k g s hA ↦ (k g s hA).mono fun _ ↦ .inl
  rw [hl]
  exact toC56 h hp C.finishGrow C.fromUtf8 hS (fun _ ↦ .inl) (phaseC h hp C.vecOp C.decodeOpAt hS (up kN) (up kO)
    (phaseD h hp (up kO) (stepE65Or h hp hks (fun _ ↦ .inr) (stepKR h hp (up kG) (r67Walk h hp C.rehash (up kM) (up kG))))))

/-- **Phases A to E**: `EntryWalk` from the contracts of `start`'s callees. -/
theorem entryWalk [Host] {c : SC} (h : SHyp c) (hp : Placed code c.k)
    (hl : Kraken.label! startLabel = Host.addrOf c.k) (C : StartCallees c.rt c.S c.H c.SM c.tb) (hS : 88 ≤ c.S) :
    EntryWalk c :=
  entryWalkOr_never.mp (entryWalkOr h hp hl C.toStartCalleesCore (randomStateSpecOr_never.mpr C.randomState).at hS)

end

#guard_axioms entryWalkOr
#guard_axioms entryWalk

end ProverX64V3Clmul.Shim.StartK
