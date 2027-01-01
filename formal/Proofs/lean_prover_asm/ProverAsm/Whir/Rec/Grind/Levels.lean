module

public import ProverAsm.Whir.Rec.Grind.Ground
public import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Heavy

/-!
# The variables left at a level

`roundsAt_mu`, `commitAt_mu`: after the folds of level `l` the model's state has the variables that the ladder gives, `muAfter`. `roundsAt_sizes`, `commitAt_sizes`: what the code's `grind` and its sampler ask of a level.
-/

namespace ProverAsm.Whir.Rec.Grind

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Model.Whir.Recursive

public section

variable {π : KeccakState → KeccakState} {levels : List Whir.Level} {start s : LevelState} {z : List E} {level : Whir.Level}

theorem levelAt_mu : ∀ l s, levelAt π levels start l = some s → s.mu = start.mu - ((levels.take l).map (·.fold)).sum
  | 0, s, h => by
    obtain rfl := Option.some.inj h
    simp
  | l + 1, s, h => by
    obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp h
    have h2 := levelAt_mu l s0 h1
    split at h
    · rename_i level next hl _
      obtain ⟨s1, h4, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨s2, z⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
      have a1 := (rounds_facts h4).1
      have b1 : s2.mu = s1.mu := (commit_facts h5).1
      have c1 : s.mu = s2.mu := (glued_facts h).1
      rw [c1, b1, a1, h2, List.take_add_one, hl]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
      omega
    · cases h

theorem roundsAt_mu {l : Nat} (h : roundsAt π levels start l = some s) : s.mu = muAfter start.mu levels l := by
  obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨level, hl, h⟩ := Option.bind_eq_some_iff.mp h
  rw [(rounds_facts h).1, levelAt_mu l s0 h1, muAfter_eq, List.take_add_one, hl]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  omega

theorem commitAt_mu {l : Nat} (h : commitAt π levels start l = some (s, z)) : s.mu = muAfter start.mu levels l := by
  obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact (commit_facts h).1.trans (roundsAt_mu h1)

/-- **The sizes of a level after its rounds.** -/
theorem roundsAt_sizes {ρ l : Nat} (h : roundsAt π levels start l = some s) (hl : Whir.ladder start.mu ρ = some levels) (hv : levels[l]? = some level) :
    0 < s.mu ∧ s.mu < 31 ∧ 0 < level.fold ∧ 0 < level.queries ∧ level.queries ≤ 1000 ∧ 1 ≤ level.logInvRate ∧ level.logInvRate ≤ 24 := by
  obtain ⟨h1, h0, h2, h3, h4, h5⟩ := ladder_sizes hl hv
  obtain ⟨h6, h7, -⟩ := ladder_range hl
  rw [roundsAt_mu h]
  have : muAfter start.mu levels l ≤ start.mu := by rw [muAfter_eq]; exact Nat.sub_le _ _
  omega

/-- **The sizes of a level where the code calls `grind`.** -/
theorem commitAt_sizes {ρ l : Nat} (h : commitAt π levels start l = some (s, z)) (hl : Whir.ladder start.mu ρ = some levels) (hv : levels[l]? = some level) :
    0 < s.mu ∧ s.mu < 31 ∧ 0 < level.queries ∧ level.queries ≤ 1000 ∧ 1 ≤ level.logInvRate ∧ level.logInvRate ≤ 24 := by
  obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a1, a2, -, a3⟩ := roundsAt_sizes h1 hl hv
  rw [(commit_facts h).1]
  exact ⟨a1, a2, a3⟩

end

end ProverAsm.Whir.Rec.Grind
