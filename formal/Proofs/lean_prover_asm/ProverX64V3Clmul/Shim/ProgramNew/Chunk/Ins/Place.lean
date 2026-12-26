module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Push
public import ProverAsm.Heavy

/-!
# A key's placement: the empty map and the descent

`PlaceStep` (`K` to the key's entry `PG`) splits on the map's root (ghost `69`, RBX at `K`):

- `PlaceEmpty`: the root `0`, the map empty; `malloc(368)` makes the root, a leaf holding the key.
- `PlaceDescend`: the root a node; the descent to the key or to a leaf, the leaf's insert, the
  splits up to the root, a new root.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- **A key's placement**: from `K` to its entry (`PG`), counted in the map, or a stop entry. -/
def PlaceStep [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w, r.Reach S K (PK rt r cj w) fun st ↦ AtAllocFailure st ∨
    r.In S PG (PPG rt r cj w) st

/-- **The empty map's placement**: from `K` with the root `0`. -/
def PlaceEmpty [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w, r.Reach S K (fun g d ↦ PK rt r cj w g d ∧ g 69 = 0)
    fun st ↦ AtAllocFailure st ∨ r.In S PG (PPG rt r cj w) st

/-- **The descent's placement**: from `K` with a root node. -/
def PlaceDescend [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w, r.Reach S K (fun g d ↦ PK rt r cj w g d ∧ g 69 ≠ 0)
    fun st ↦ AtAllocFailure st ∨ r.In S PG (PPG rt r cj w) st

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **A key's placement** from the empty map's and the descent's. -/
theorem place_step_of (he : PlaceEmpty rt S) (hd : PlaceDescend rt S) : PlaceStep rt S := by
  intro r hr cj w g st hA
  by_cases h0 : g 69 = 0
  · exact he r hr cj w g st { hA with p := ⟨hA.p, h0⟩ }
  · exact hd r hr cj w g st { hA with p := ⟨hA.p, h0⟩ }

end

end

#guard_axioms place_step_of

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
