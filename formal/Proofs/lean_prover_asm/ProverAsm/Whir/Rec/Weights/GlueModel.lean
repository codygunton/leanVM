module

public import ProverAsm.Whir.Rec.Weights.States
public import ProverAsm.Model.Whir.Recursive.LevelAt
public import ProverAsm.Whir.Rec.Rounds.Sizes
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Heavy

/-!
# The glue: the model's side

- `opened_tables`: after a level's openings the weight, the folded polynomial and the out-of-domain point have the sizes that the model asks; `glued_level`: with the glued weight the state is the next level's.
-/

namespace ProverAsm.Whir.Rec.Weights

open ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Rounds
open ProverAsm.Model.Whir.Recursive
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- The state with the glued weight. -/
def gluedState (s : LevelState) (z : List E) (qs : List Nat) (lam : E) : LevelState := { s with w := glueTablesA lam s.w [eqTable z, inducedTable s qs lam] }

end

public section

section
variable {π : KeccakState → KeccakState} {levels : List Whir.Level} {start s : LevelState} {z : List E} {qs : List Nat} {lam : E} {level next : Whir.Level}

/-- **The sizes of the tables after a level's openings.** -/
theorem opened_tables {ρ i : Nat} (hl : Whir.ladder start.mu ρ = some levels) (hp : start.p.size = 2 ^ start.mu) (hw : start.w.size = 2 ^ start.mu) (hv : levels[i]? = some level) (h : openedAt π levels start i = some (s, z, qs, lam)) :
    s.p.size = 2 ^ s.mu ∧ s.w.size = 2 ^ s.mu ∧ z.length = s.mu := by
  obtain ⟨⟨s1, z1, qs1, lam1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s2, h2, h⟩ := Option.map_eq_some_iff.mp h
  obtain rfl : s2 = s := congrArg (·.1) h
  obtain rfl : z1 = z := congrArg (·.2.1) h
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨⟨s3, z3⟩, h3, h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨level', h4, h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨q, -, h1⟩ := Option.map_eq_some_iff.mp h1
  obtain rfl : { s3 with ps := q.2 } = s1 := congrArg (·.1) h1
  obtain rfl : z3 = z1 := congrArg (·.2.1) h1
  obtain ⟨s4, h5, h3⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨n', -, h3⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨s5, h6, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨level'', h7, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain rfl : level = level'' := Option.some.inj (hv.symm.trans h7)
  have a1 := (ProverAsm.Whir.Rec.Grind.ladder_sizes hl hv).1
  rw [ProverAsm.Whir.Rec.Grind.muAfter_eq, List.take_add_one, hv] at a1
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at a1
  have hmu := ProverAsm.Whir.Rec.Grind.levelAt_mu i s5 h6
  have h8 := levelAt_sized hp hw i s5 (by omega) h6
  have hk : level.fold ≤ s5.mu := by omega
  rw [rounds_eq h8.1 h8.2 hk] at h5
  cases h5
  obtain ⟨b1, b2, b3, -⟩ := roundIter_facts (π := π) h8.1 h8.2 hk
  obtain ⟨c1, c2, c3, -⟩ := commit_facts h3
  have hz := commit_point h3
  exact ⟨by show s3.p.size = 2 ^ s3.mu; rw [c2, c1, b1, b2], by show s3.w.size = 2 ^ s3.mu; rw [c3, c1, b1, b3], by show z3.length = s3.mu; rw [hz, c1]⟩

/-- **With the glued weight the state is the one with which the next level starts.** -/
theorem glued_level {i : Nat} (hv : levels[i]? = some level) (hnx : levels[i + 1]? = some next) (h : openedAt π levels start i = some (s, z, qs, lam)) : levelAt π levels start (i + 1) = some (gluedState s z qs lam) := by
  obtain ⟨⟨s1, z1, qs1, lam1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s2, h2, h⟩ := Option.map_eq_some_iff.mp h
  obtain rfl : s2 = s := congrArg (·.1) h
  obtain ⟨rfl, rfl, rfl⟩ : z1 = z ∧ qs1 = qs ∧ lam1 = lam := ⟨congrArg (·.2.1) h, congrArg (·.2.2.1) h, congrArg (·.2.2.2) h⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨⟨s3, z3⟩, h3, h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨level', h4, h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨q, hq, h1⟩ := Option.map_eq_some_iff.mp h1
  obtain rfl : { s3 with ps := q.2 } = s1 := congrArg (·.1) h1
  obtain ⟨rfl, rfl, rfl⟩ : z3 = z1 ∧ q.1.1 = qs1 ∧ q.1.2 = lam1 := ⟨congrArg (·.2.1) h1, congrArg (·.2.2.1) h1, congrArg (·.2.2.2) h1⟩
  obtain rfl : level = level' := Option.some.inj (hv.symm.trans h4)
  obtain ⟨s4, h5, h3⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨n', hn', h3⟩ := Option.bind_eq_some_iff.mp h3
  obtain rfl : next = n' := Option.some.inj (hnx.symm.trans hn')
  obtain ⟨s5, h6, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨level'', h7, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain rfl : level = level'' := Option.some.inj (hv.symm.trans h7)
  show (levelAt π levels start i).bind _ = _
  rw [h6, Option.bind_some, hv, hnx]
  show (s5.rounds π level.fold).bind _ = _
  rw [h5, Option.bind_some, h3, Option.bind_some, hq, Option.bind_some]
  show (s3.cs[i]?).map _ = _
  rw [show s3.cs[i]? = some t from ht]
  rfl

end

#guard_axioms opened_tables
#guard_axioms glued_level

end

end ProverAsm.Whir.Rec.Weights
