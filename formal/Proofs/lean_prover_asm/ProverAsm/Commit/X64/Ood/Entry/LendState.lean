module

public import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# A state in which the runtime already has some live blocks

`drop_glue::<Trace>` frees the trace's blocks in `prove_execution` before the commitment. `Quiet` has no place for a
call that frees a live block. But the call is quiet for the state in which the runtime already has these blocks:
`lend σ bs`, `σ` that also owns the bytes of `bs` and does not show them as live. `lendRt` is the runtime whose
invariant is `rt`'s, or `rt`'s for the state before the loan. It exists only to state the facts at `lend σ bs`.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **`σ` with the blocks `bs` already the runtime's.** -/
def lend (σ : RtState) (bs : List (BitVec 64 × Nat)) : RtState :=
  { σ with own := fun q ↦ σ.own q ∨ InRegions bs q, live := σ.live.filter fun b ↦ decide (b ∉ bs) }

/-- The runtime `rt` that also takes the states that lend `bs`. -/
def lendRt (rt : Runtime) (bs : List (BitVec 64 × Nat)) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := rt.Inv σ d ∨ ∃ r, σ = lend r bs ∧ rt.Inv r d
  inv_frame := by
    rintro σ d d' (h | ⟨r, rfl, h⟩) hd
    · exact .inl (rt.inv_frame σ d d' h hd)
    · exact .inr ⟨r, rfl, rt.inv_frame r d d' h fun p hp ↦ hd p (.inl hp)⟩
  inv_rec := by
    rintro σ d (h | ⟨r, rfl, h⟩) i hi ht
    · exact rt.inv_rec σ d h i hi ht
    · obtain ⟨h1, v, h2, h3, h4⟩ := rt.inv_rec r d h i hi ht
      exact ⟨fun q hq ↦ .inl (h1 q hq), v, h2, h3, fun hv ↦ ⟨fun q hq ↦ .inl ((h4 hv).1 q hq), (h4 hv).2⟩⟩
  inv_tls := by
    rintro σ σ' d (h | ⟨r, rfl, h⟩) (h' | ⟨r', rfl, h'⟩)
    · exact rt.inv_tls σ σ' d h h'
    · exact rt.inv_tls σ r' d h h'
    · exact rt.inv_tls r σ' d h h'
    · exact rt.inv_tls r r' d h h'

theorem mem_lend {σ : RtState} {bs : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} :
    b ∈ (lend σ bs).live ↔ b ∈ σ.live ∧ b ∉ bs := by simp [lend]

end

#guard_axioms mem_lend

end ProverAsm.Commit.X64.Ood.Entry
