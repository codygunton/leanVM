module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Grow

/-!
# A key's insert, from its placement

`InsertStep` (`K` to `H`) is the key's placement in the map (`PlaceStep`, `K` to the key's entry
`PG`: the descent, a leaf's insert, the splits and the climb, a new root) and its push
(`push_step`, `PG` to `H`). `chunk_step_of_place` gives `ChunkStep` from the placement.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Statement.RawVec (GrowOneSpecFor)

set_option Elab.async false

@[expose] public section

/-- **A key's placement**: from `K` to its entry (`PG`), counted in the map, or a stop entry. -/
def PlaceStep [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w, r.Reach S K (PK rt r cj w) fun st ↦ AtStop st ∨
    r.In S PG (PPG rt r cj w) st

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **A key's insert** from its placement and `grow_one`'s contract. -/
theorem insert_step_of (hpl : PlaceStep rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hgrow : GrowOneSpecFor pnGrowOneSym 2 2 rt Sc) : InsertStep rt S := by
  intro r hr cj w g st hA
  refine Eventually.bind (hpl r hr cj w g st hA) fun st1 h => ?_
  rcases h with h | ⟨g1, hA1⟩
  · exact .done _ (.inl h)
  · exact push_step hr hS hSc hgrow cj w g1 st1 hA1

/-- **W4 from a key's placement.** -/
theorem chunk_step_of_place (hpl : PlaceStep rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hgrow : GrowOneSpecFor pnGrowOneSym 2 2 rt Sc) : ChunkStep rt S :=
  chunk_step_of (insert_step_of hpl hS hSc hgrow) hS

end

end

#guard_axioms chunk_step_of_place

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
