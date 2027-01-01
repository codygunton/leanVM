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

/-- Two pieces of code in one program do not meet, if neither has the other's first label. -/
theorem apart_of_heads [Host] {F G : List Directive} {k q : Nat} {f g : Kraken.Label} (hF : NativeRustcX64.Placed F k) (hG : NativeRustcX64.Placed G q)
    (f0 : F[0]? = some (.label f)) (g0 : G[0]? = some (.label g)) (hf : (G.all fun d ↦ !d.isLabel f) = true) (hg : (F.all fun d ↦ !d.isLabel g) = true) : ∀ i < G.length, ¬ Body k F.length (q + i) := by
  have at' : ∀ {L : List Directive} {a j : Nat}, NativeRustcX64.Placed L a → j < L.length → Host.prog[a + j]? = L[j]? := fun h hj ↦
    (List.isInfixAt_iff_getElem?.1 h.1 _ hj).trans (List.getElem?_eq_getElem hj).symm
  have no : ∀ {L : List Directive} {l : Kraken.Label}, (L.all fun d ↦ !d.isLabel l) = true → .label l ∉ L := fun {L l} h hm ↦ by
    have h1 := List.all_eq_true.1 h _ hm
    have h2 : (Kraken.Directive.label l : Directive).isLabel l = true := Kraken.Directive.isLabel_iff.2 rfl
    rw [h2] at h1
    cases h1
  intro i hi ⟨h1, h2⟩
  rcases Nat.le_total k q with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have e := (at' hF (j := j) (by omega)).symm.trans (at' hG (j := 0) (by omega))
    exact no hg (List.mem_of_getElem? (e.trans g0))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have e := (at' hG (j := j) (by omega)).symm.trans (at' hF (j := 0) (by omega))
    exact no hf (List.mem_of_getElem? (e.trans f0))

/-- **`__rust_alloc` beside the library**, in the program of the prover's functions. -/
theorem rust_alloc : ∃ k, ∀ {B S : Nat}, 16 ≤ S → @LibRun.RustAllocSpec (beside Place.All.host k (libcOf libNames).length) (wrt B) S := by
  obtain ⟨k, hp⟩ := lib_placed
  obtain ⟨q, hc⟩ := all_placed (f := ProverAsm.Witness.Place.Isa1.fRustcRustAlloc) (in_Isa1 (List.mem_of_getElem? (show ProverAsm.Witness.Place.Isa1.fns[42]? = some ProverAsm.Witness.Place.Isa1.fRustcRustAlloc from rfl)))
  exact ⟨k, fun hS ↦ @rust_alloc_beside Place.All.host libNames k _ _ hp Place.All.host_dfKept q hc (@apart_of_heads Place.All.host _ _ k q _ _ hp hc rfl rfl (by decide +kernel) (by decide +kernel)) hS⟩

end

end ProverAsm.Witness.MallocBeside

#guard_axioms ProverAsm.Witness.MallocBeside.rust_alloc
