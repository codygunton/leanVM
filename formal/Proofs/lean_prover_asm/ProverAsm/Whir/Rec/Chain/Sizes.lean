module

public import ProverAsm.Whir.Rec.Rounds.Sizes
public import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Whir.Rec.Grind.Ground
import ProverAsm.Heavy

/-!
# The chain of the levels: the sizes at each point

The proof at the call of `grind` is at most some thousand bytes longer than at the prover's call (`commitAt_length`): the bound that `grind_queried` asks and that `commit_grind` does not give.
-/

namespace ProverAsm.Whir.Rec.Chain

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover ProverAsm.Model.Transcript ProverAsm.Model.Whir.Recursive ProverAsm.Whir.Rec.Rounds ProverAsm.Whir.Rec.Grind

public section

variable {π : KeccakState → KeccakState} {levels : List Whir.Level} {start s : LevelState} {l ρ : Nat} {level : Whir.Level} {z : List E}

/-- After the rounds of a level the proof has at most 12000 bytes more than at the start. -/
theorem roundsAt_length (hl : Whir.ladder start.mu ρ = some levels) (hv : levels[l]? = some level) (h : roundsAt π levels start l = some s) : s.ps.proof.length ≤ start.ps.proof.length + 12000 := by
  obtain ⟨before, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨level', hv', h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl : level = level' := Option.some.inj (hv.symm.trans hv')
  have h1 := (ladder_sizes hl hv).1
  have h2 := (ladder_range hl).1
  have h3 := ladder_length hl
  have hl1 := (List.getElem?_eq_some_iff.mp hv).1
  rw [muAfter_eq, List.take_add_one, hv] at h1
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at h1
  have h4 := levelAt_proof l before hb
  have h5 := rounds_proof h
  omega

/-- The same at the call of `grind`. -/
theorem commitAt_length (hl : Whir.ladder start.mu ρ = some levels) (hv : levels[l]? = some level) (h : commitAt π levels start l = some (s, z)) : s.ps.proof.length ≤ start.ps.proof.length + 13000 := by
  obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next, -, h⟩ := Option.bind_eq_some_iff.mp h
  have h2 := roundsAt_length hl hv h1
  have h3 := commit_proof h
  omega

end

end ProverAsm.Whir.Rec.Chain

#guard_axioms ProverAsm.Whir.Rec.Chain.commitAt_length
