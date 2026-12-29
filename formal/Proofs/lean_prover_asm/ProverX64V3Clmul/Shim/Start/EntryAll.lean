module

public import ProverX64V3Clmul.Shim.Start.WalkD
public import ProverX64V3Clmul.Shim.Start.Main
public import ProverX64V3Clmul.Shim.Start.Err
public import ProverX64V3Clmul.Shim.Start.PNew
public import ProverX64V3Clmul.Shim.Start.FGLoopG
import ProverAsm.Heavy

/-!
# `start`'s entry walk, phases A to E, and `start`'s contract from its phases

`entryWalk`: `EntryWalk` (`Shim/Start/Main.lean`) from the phases' walks (`phaseA`, `phaseB`,
`phaseC`, `phaseD`, `stepE65`, `stepKR`, `r67Walk`).

`start_spec`: `start` meets `StartSpecK` from its callees' contracts (`StartCallees`); every phase's walk is proved
(`entryWalk`, `fgWalk`, `tailWalk`, `errWalk`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

section
variable [Host] {c : SC}

/-- **Phases A to E**: `EntryWalk` from the phases' walks. -/
theorem entryWalk (h : SHyp c) (hp : Placed code c.k) (hl : Kraken.label! startLabel = Host.addrOf c.k)
    (C : StartCallees c.rt c.S c.H c.SM c.tb)
    (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.opSym 8 48 c.rt c.S) (hS : 88 ≤ c.S) :
    EntryWalk c := by
  intro kG kM kO kN
  rw [hl]
  exact toC56 h hp C.finishGrow C.fromUtf8 hS (phaseC h hp hvw C.decodeOpAt hS kN kO
    (phaseD h hp kO (stepE65 h hp C.randomState (stepKR h hp kG (r67Walk h hp C.rehash kM kG)))))

end

/-- **`start`'s contract** from its callees' contracts, with a callee stack of at least `88` bytes. -/
theorem start_spec [Host] {rt : Runtime} {S : Nat} {H : Hasher} {SM : BitVec 64 → Prop} {k : Nat}
    {tb : BitVec 64} (hp : Placed code k) (hl : Kraken.label! startLabel = Host.addrOf k)
    (C : StartCallees rt S H SM tb) (hS : 88 ≤ S) : StartSpecK shimRepr rt (S + fsz) SM tb :=
  start_spec_of (H := H) hp hl fun c _ hrt hS' hH hSM htb h hT hp' hl' ↦ by
    rw [← hrt, ← hS', ← hH, ← hSM, ← htb] at C
    rw [← hS'] at hS
    exact ⟨entryWalk h hp' hl' C C.vecOp hS,
      fgWalk h hp' C.decodeHint C.pushRHint C.insert C.rhintVecDrop C.optRHintVecDrop C.vecRHint
        C.vecOp C.stringOf C.vecF192 C.extend C.pushCol C.pushElem C.f192VecVecDrop C.free,
      tailWalk h hp' C hT, errWalk h hp' C⟩

#guard_axioms entryWalk
#guard_axioms start_spec

end

end ProverX64V3Clmul.Shim.Start
