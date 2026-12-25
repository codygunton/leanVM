module

public import ProverAsm.ScratchClause
public import ProverAsm.Witness.EntryImg

/-!
# `SharedApart` at the state of two workers

`sharedApart_two`: at the state of two workers (`EntryImg.lean`, path `two`) the entry's premise gives `SharedApart`, so
the pool-side condition of a call that dispatches is met at a state with a started worker. `TABLES` and `TABLE` are not
built there: the scratches are checked against real blocks only for the pool's memory.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.ScratchClause ProverAsm.Statement.X64

-- `mem` is a concrete memory: where `(mJ r).dmem` meets `mem r`, only `mJ` may unfold.
seal mem

/-- **`SharedApart` holds with two workers**, at every budget `S ≤ 2 ^ 30`, for a call that writes only the call's
objects. -/
theorem sharedApart_two [Kraken.Labels] (P : LabelPlan) {S : Nat} (hS : S ≤ 2 ^ 30)
    (hst : StackOk (mJ .two) (2 ^ 30)) {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ p, ProverAsm.Statement.Commit.X64.InRegions rs p → CallObjects (mJ .two) (2 ^ 30) 1 RJ bufJ 1 p) :
    ProverAsm.Statement.Commit.X64.SharedApart (σJ .two) S poolJ wpJ 2 (hostWorkerCell tb0) scJ rs (mJ .two) :=
  sharedApart_of_entry (entryImg P .two (le_refl _) (.inl rfl)) hst hS rfl (poolReadyCore P (r := .two) (by decide)) rfl
    (fun _ h ↦ Or.inr h) (scratches_off P (r := .two) (by decide)).1 (scratches_off P (r := .two) (by decide)).2 hrs

#guard_axioms sharedApart_two

end ProverAsm.Witness.EntryImg

end
