module

public import ProverX64V3Clmul.Shim.Start.WalkD
public import ProverX64V3Clmul.Shim.Start.Main
public import ProverX64V3Clmul.Shim.Start.Err
import ProverAsm.Heavy

/-!
# `start`'s entry walk, phases A to E, and `start`'s contract from its phases

`entryWalk`: `EntryWalk` (`Shim/Start/Main.lean`) from the phases' walks (`phaseA`, `phaseB`,
`phaseC`, `phaseD`, `stepE65`, `stepKR`), given the walk from `r67` (`reserve_rehash` and its
result, to `errMap` or `group`).

`start_spec`: `start` meets `StartSpecStop` from its callees' contracts (`StartCallees`), the
entry's `KEYS` facts (`KeysEntry`), and the phases' walks not proved here: `r67`'s, phases F and
G's (`FGWalk`), phase H's (`TailWalk`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

section
variable [Host] {c : SC}

/-- **`r67`'s walk**: `reserve_rehash` for the lists, its failure to `errMap`, else to `group`. -/
def R67Walk (c : SC) : Prop :=
  Ends c errMap (PErrMap c) → Ends c group (PGroup c) → Ends c r67 (PR67 c)

/-- **Phases A to E**: `EntryWalk` from the phases' walks, given `r67`'s. -/
theorem entryWalk (h : SHyp c) (hp : Placed code c.k) (hl : Kraken.label! startLabel = Host.addrOf c.k)
    {tb : BitVec 64} (C : StartCallees c.rt c.S c.H c.SM tb)
    (hvw : VwSpecL Callees.VecWith.opSym 8 48 c.rt c.S) (hS : 88 ≤ c.S) (hke : KeysEntry c tb)
    (hR : R67Walk c) : EntryWalk c := by
  intro kG kM kO kN
  rw [hl]
  exact toC56 h hp C.finishGrow C.fromUtf8 hS (phaseC h hp hvw C.decodeOpAt hS kN kO
    (phaseD h hp kO (stepE65 h hp hke C.randomState (stepKR h hp kG (hR kM kG)))))

end

/-- **`start`'s contract** from its callees' contracts, for every call: the entry's `KEYS` facts,
`vec_with::<Op>`'s contract with the hole left alone, a callee stack of at least `88` bytes, and
the walks of `r67`, phases F and G, phase H. -/
theorem start_spec [Host] {rt : Runtime} {S : Nat} {H : Hasher} {SM : BitVec 64 → Prop} {k : Nat}
    {tb : BitVec 64} (hp : Placed code k) (hl : Kraken.label! startLabel = Host.addrOf k)
    (C : StartCallees rt S H SM tb) (hvw : VwSpecL Callees.VecWith.opSym 8 48 rt S) (hS : 88 ≤ S)
    (hw : ∀ c : SC, c.k = k → c.rt = rt → c.S = S → c.H = H → c.SM = SM → SHyp c →
      KeysEntry c tb ∧ R67Walk c ∧ FGWalk c ∧ TailWalk c) :
    StartSpecStop shimRepr rt (S + fsz) SM :=
  start_spec_of hp hl fun c hk hrt hS' hH hSM h hp' hl' ↦ by
    obtain ⟨hke, hR, hFG, hT⟩ := hw c hk hrt hS' hH hSM h
    rw [← hrt, ← hS', ← hH, ← hSM] at C
    rw [← hrt, ← hS'] at hvw
    rw [← hS'] at hS
    exact ⟨entryWalk h hp' hl' C hvw hS hke hR, hFG, hT, errWalk h hp' C⟩

#guard_axioms entryWalk
#guard_axioms start_spec

end

end ProverX64V3Clmul.Shim.Start
