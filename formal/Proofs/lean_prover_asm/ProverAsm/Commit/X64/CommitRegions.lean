module

public import ProverAsm.Commit.X64.RegionsRo

/-!
# The regions of `CommitPre`

`CommitPre`'s clause on its regions is `RegionsRo`: the message, the results, the vtables and the round constants, and the tables, of which two may share bytes. Its other clauses
speak of one list, with the tables between the results and the vtables. This module reads the first by the second:

- `CommitPre.regionsRo`: the clause;
- `CommitPre.regionEntry`: a region of the list is off the stack, none of the runtime's and apart from the GOT slots;
- `CommitPre.result_apart`: a result is apart from the message and from each read-only region;
- `RegionsRo.of_entry`: the clause at another state, from its facts on single regions.
-/

namespace ProverAsm.Statement.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit LeanVM.Parameters

public section

variable [Kraken.Labels] {σ σ' : RtState} {m m' : MachineData} {S S' : Nat} {rs ts : List (BitVec 64 × Nat)}

/-- **`RegionsRo` at another state**: the pairs do not depend on the state. -/
theorem RegionsRo.of_entry (h : RegionsRo σ m S rs ts)
    (he : ∀ r ∈ rs ++ ts, OffStack m' S' r.1 r.2 ∧ (∀ i < r.2, ¬ σ'.own (off r.1 i)) ∧ GotApart r.1 r.2) : RegionsRo σ' m' S' rs ts :=
  ⟨⟨fun r hr ↦ he r (List.mem_append_left _ hr), h.pw⟩, fun t ht ↦ he t (List.mem_append_right _ ht), h.2.2⟩

omit [Kraken.Labels] in
/-- The tables in their place in `CommitPre`'s list. -/
theorem mem_tables_mid {α : Type} {r : α} {X T V R : List α} (h : r ∈ X ++ V ++ R ++ T) : r ∈ X ++ T ++ V ++ R := by
  simp only [List.mem_append] at h ⊢
  rcases h with ((h | h) | h) | h <;> simp only [h, true_or, or_true]

omit [Kraken.Labels] in
private theorem mem_tables_end {α : Type} {r : α} {X T V R : List α} (h : r ∈ X ++ T ++ V ++ R) : r ∈ X ++ (V ++ R) ++ T := by
  simp only [List.mem_append] at h ⊢
  rcases h with ((h | h) | h) | h <;> simp only [h, true_or, or_true]

variable {rt : Runtime} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {loc : CommitLoc} {msg : List K}

/-- **`CommitPre`'s clause on its regions.** -/
theorem CommitPre.regionsRo (h : CommitPre rt S σ T pool wp cell sc loc msg m) :
    RegionsRo σ m S (((loc.msg m, 8 * msg.length) :: loc.results m) ++ (vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])) (tableRegions commitTables) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := h
  rw [← List.append_assoc]
  exact hR

/-- **A region of `CommitPre`** is off the stack, none of the runtime's and apart from the GOT slots. -/
theorem CommitPre.regionEntry (h : CommitPre rt S σ T pool wp cell sc loc msg m) {r : BitVec 64 × Nat}
    (hr : r ∈ (loc.msg m, 8 * msg.length) :: loc.results m ++ tableRegions commitTables ++
      vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) :
    OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 :=
  h.regionsRo.entry (mem_tables_end hr)

/-- **A result is apart from the message and from the read-only regions.** -/
theorem CommitPre.result_apart (h : CommitPre rt S σ T pool wp cell sc loc msg m) {q r : BitVec 64 × Nat} (hq : q ∈ loc.results m)
    (hr : r = (loc.msg m, 8 * msg.length) ∨ r ∈ tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) : Apart q.1 q.2 r.1 r.2 := by
  have hR := h.regionsRo
  obtain ⟨hX, -, hXr⟩ := List.pairwise_append.mp hR.pw
  have hqX : q ∈ (loc.msg m, 8 * msg.length) :: loc.results m := List.mem_cons_of_mem _ hq
  rcases hr with rfl | hr
  · exact ProverAsm.Commit.X64.Apart.symm ((List.pairwise_cons.mp hX).1 q hq)
  · rw [List.append_assoc] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hR.cross' (List.mem_append_left _ hqX) hr
    · exact hXr q hqX r hr

end

end ProverAsm.Statement.Commit.X64
