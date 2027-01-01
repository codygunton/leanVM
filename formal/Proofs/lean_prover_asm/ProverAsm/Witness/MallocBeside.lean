module

public import ProverAsm.Witness.Place.Entry
public import ProverAsm.Runtime.LibcWitness.MallocStep

/-!
# An experiment: `malloc` beside the prover's functions

`All.lean`'s host places the prover's functions and the model library, each label once. With the library's code taken out and the library beside it as abstract steps, `__rust_alloc` meets its
contract. The theorem has no premise.
-/

namespace ProverAsm.Witness.MallocBeside

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.MallocStep
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Entry

public section

/-- **`__rust_alloc` beside the library**, in the program of the prover's functions. -/
theorem rust_alloc : ∃ k, ∀ {B S : Nat}, 16 ≤ S → @LibRun.RustAllocSpec (beside Place.All.host k (libcOf libNames).length) (wrt B) S := by
  obtain ⟨k, hp⟩ := lib_placed
  obtain ⟨q, hc⟩ := all_placed (f := ProverAsm.Witness.Place.Isa1.fRustcRustAlloc) (in_Isa1 (List.mem_of_getElem? (show ProverAsm.Witness.Place.Isa1.fns[42]? = some ProverAsm.Witness.Place.Isa1.fRustcRustAlloc from rfl)))
  exact ⟨k, fun hS ↦ @rust_alloc_beside Place.All.host libNames k _ _ hp Place.All.host_dfKept q hc (fun i hi ⟨h1, h2⟩ ↦ by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h1
    exact @off_of_apart Place.All.host _ _ k q i hp hc (by decide +kernel) hi j (by omega) hj.symm) hS⟩

end

end ProverAsm.Witness.MallocBeside

#guard_axioms ProverAsm.Witness.MallocBeside.rust_alloc
