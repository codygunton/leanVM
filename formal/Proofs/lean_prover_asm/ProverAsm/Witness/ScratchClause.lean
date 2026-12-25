module

public import ProverAsm.ScratchClause
public import ProverAsm.Witness.EntryImg

/-!
# The scratches' clause at the state of two workers

`clause_two`: the state of two workers (`EntryImg.lean`, path `two`) meets the clause of `ProverAsm/ScratchClause.lean`,
and hence `SharedApart` (`sharedApart_two`). `not_clause_bad`: the counterexample's scratches (`scBad`) do not meet it.
So the clause is satisfiable with a started worker, and it excludes the counterexample.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement ProverAsm.ScratchClause
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier

variable [Kraken.Labels]

/-- **The clause holds** with two workers: the scratches are off the pool's memory and `TABLES`' buffers, and worker
`1`'s cell is off the dispatcher's thread-local cells. (`TABLE` is not built.) -/
theorem clause_two (P : LabelPlan) :
    ScratchesOff hostScratchOff (LJ .two) (PoolMem poolJ wpJ 2 (mem .two)) ∧
      ScratchesOff hostScratchOff (LJ .two) (InRegions (Build.X64.gPowBlocks (mem .two))) ∧
      WorkersOffTls tb0 (hostWorkerCell tb0) hostScratchOff (LJ .two) := by
  refine ⟨fun s hs p hp hq ↦ ?_, fun _ _ _ _ h ↦ noBlocks P h, fun s hs h0 p hp hq ↦ ?_⟩
  · have h1 : 0x10000080 ≤ p.toNat ∧ p.toNat < 0x10000390 := by
      rcases poolMem_cases hq with h | h | h
      · have := (inRange_lit_iff (a := 0x10000080) (n := 640) (by decide)).1 h
        omega
      · have := (inRange_lit_iff (a := 0x10000320) (n := 48) (by decide)).1 h
        omega
      · have := (inRange_lit_iff (a := 0x10000360) (n := 48) (by decide)).1 h
        omega
    rcases List.mem_cons.1 hs with rfl | hs
    · rcases hp with hp | hp
      · have := inRange_win (scratch_bounds P) (by decide) hp
        omega
      · exact Nat.not_lt_zero _ hp
    · obtain rfl := List.mem_singleton.1 hs
      rcases hp with hp | hp
      · have := inRange_win (scratch1_bounds P) (by decide) hp
        omega
      · have := (inRange_lit_iff (a := 0x100003C0) (n := 128) (by decide)).1 hp
        omega
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact h0 rfl
    · obtain rfl := List.mem_singleton.1 hs
      have h1 := inRange_win (scratch1_bounds P) (by decide) hp
      have h2 := tlsCells_win P hq
      omega

/-- **`SharedApart` holds with two workers**, for a call that writes no region. -/
theorem sharedApart_two (P : LabelPlan) {S : Nat} (hS : S ≤ 2 ^ 30) (hst : StackOk (mJ .two) (2 ^ 30)) :
    ProverAsm.Statement.Commit.X64.SharedApart (σJ .two) S poolJ wpJ 2 (hostWorkerCell tb0) scJ [] (mJ .two) :=
  sharedApart_of_entry (entryImg P .two (n := 2 ^ 30) (unit := 1) (le_refl _) (.inl rfl)) hst hS rfl
    (poolReadyCore P (r := .two) (by decide)) rfl (fun _ h ↦ Or.inr h) (clause_two P).1 (clause_two P).2.2
    fun _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil

/-- **The counterexample's scratches do not meet the clause.** -/
theorem not_clause_bad :
    ¬ ScratchesOff hostScratchOff (scratchedOf scBad 2) (PoolMem poolJ wpJ 2 (mem .two)) := fun h ↦ by
  have hin : InRange poolJ scratchCellBytes poolJ := by
    unfold InRange
    decide
  refine scratchesOff_iff.1 h 1 (by decide) poolJ (.inl ?_)
    ⟨le_refl _, .inl (Nat.lt_of_lt_of_le hin (by decide))⟩
  rw [scratchCell_bad]
  exact hin

#guard_axioms clause_two
#guard_axioms sharedApart_two
#guard_axioms not_clause_bad

end ProverAsm.Witness.EntryImg

end
