module

public import ProverAsm.Model.Whir.Recursive.LevelAt
public import ProverAsm.Model.Whir.Recursive.Commit
import ProverAsm.Heavy

/-!
# The model's state at a level's queries

- `level_ok`: what the ladder's table gives for each level after the first: four folds, a small rate, a small number of queries, at least one.
- `queriesAt_facts`: at the queries of level `l`, the variables, the number of the queries and their range.
- `tree_at`: the tree that a later level opens is the one of the polynomial with which the level starts.
-/

namespace ProverAsm.Model.Whir.Recursive

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Transcript (ProverState)

public section

variable {π : KeccakState → KeccakState}

/-! ## The queries -/

/-- A program that only samples, then a function of its value. -/
theorem play_follow_bind {α β : Type} [Inhabited α] [Inhabited β] {P : VerifierProgram α} (h : Samples P) (f : α → β) (ps : ProverState) :
    play π (Script.follow (P.bind fun a ↦ .ret (f a))) ps = (play π (Script.follow P) ps).map fun r ↦ (f r.1, r.2) := by
  induction h generalizing ps with
  | ret a => rfl
  | sample _ ih => exact ih _ _

theorem play_queriesAux (d : Nat) : ∀ (fuel n : Nat) (ps : ProverState) (qs : List Nat) (ps' : ProverState), play π (Script.follow (sampleQueriesAux d fuel n)) ps = some (qs, ps') →
    (∀ q ∈ qs, q < 2 ^ d) ∧ (1 ≤ d → d ≤ 192 → n ≤ fuel → qs.length = n)
  | 0, n, ps, qs, ps', h => by
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ hn ↦ (Nat.le_zero.mp hn).symm⟩
  | fuel + 1, n, ps, qs, ps', h => by
    unfold sampleQueriesAux at h
    by_cases h0 : n = 0
    · rw [ite_eq_left h0] at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ _ ↦ h0.symm⟩
    · rw [ite_eq_right h0] at h
      have h : play π (Script.follow ((sampleQueriesAux d fuel (n - min (192 / d) n)).bind fun rest ↦
          .ret ((List.range (min (192 / d) n)).map (fun c ↦ (eToNat (ps.sample π).1 >>> (c * d)) % 2 ^ d) ++ rest))) (ps.sample π).2 = some (qs, ps') := h
      rw [play_follow_bind (samples_queries d fuel _), Option.map_eq_some_iff] at h
      obtain ⟨⟨r, ps1⟩, h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := play_queriesAux d fuel _ _ _ _ h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      refine ⟨fun q hq ↦ ?_, fun hd hd' hn ↦ ?_⟩
      · rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
          exact Nat.mod_lt _ (Nat.two_pow_pos d)
        · exact h3 q hq
      · have : 1 ≤ 192 / d := (Nat.one_le_div_iff (by omega)).mpr hd'
        rw [List.length_append, List.length_map, List.length_range, h4 hd hd' (by omega)]
        omega

/-- **The queries of a level**: each in the domain, and as many as the level asks. -/
theorem queries_facts {s : LevelState} {level : Whir.Level} {qs : List Nat} {lam : E} {ps : ProverState} (h : s.queries π level = some ((qs, lam), ps)) :
    (∀ q ∈ qs, q < 2 ^ (s.mu + level.logInvRate)) ∧ (1 ≤ s.mu + level.logInvRate → s.mu + level.logInvRate ≤ 192 → qs.length = level.queries) := by
  have h : ((s.ps.grind π Whir.queryGrindingBits).bind fun ps1 ↦
      play π ((Script.follow (sampleQueries (s.mu + level.logInvRate) level.queries)).bind fun qs ↦ Script.sampleE.bind fun lam ↦ .ret (qs, lam)) ps1) = some ((qs, lam), ps) := h
  obtain ⟨ps1, -, h⟩ := Option.bind_eq_some_iff.mp h
  have split : ∀ {P : VerifierProgram (List Nat)}, Samples P → ∀ ps1, play π ((Script.follow P).bind fun qs ↦ Script.sampleE.bind fun lam ↦ .ret (qs, lam)) ps1 = some ((qs, lam), ps) →
      ∃ ps2, play π (Script.follow P) ps1 = some (qs, ps2) := fun hP ↦ by
    induction hP with
    | ret a =>
      intro ps1 h
      have h : some ((a, (ps1.sample π).1), (ps1.sample π).2) = some ((qs, lam), ps) := h
      obtain ⟨h, -⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact ⟨_, rfl⟩
    | sample _ ih => exact fun ps1 h ↦ ih _ _ h
  obtain ⟨ps2, h⟩ := split (samples_queries _ _ _) ps1 h
  obtain ⟨h1, h2⟩ := play_queriesAux _ _ _ _ _ _ h
  exact ⟨h1, fun a b ↦ h2 a b (Nat.le_refl _)⟩

/-! ## The openings of the transcript -/

theorem addScalar_openings (ps : ProverState) (x : E) : (ps.addScalar π x).openings = ps.openings := by simp only [ProverState.addScalar, ProverState.send]

theorem sample_openings (ps : ProverState) : (ps.sample π).2.openings = ps.openings := by simp only [ProverState.sample]

/-- The moves of a level add no opening. -/
theorem play_openings {α : Type} (S : Script α) : ∀ (ps : ProverState) (r : α × ProverState), play π S ps = some r → r.2.openings = ps.openings := by
  induction S with
  | ret a =>
    intro ps r h
    obtain rfl := Option.some.inj h
    rfl
  | send x S ih => exact fun ps r h ↦ (ih (ps.addScalar π x) r h).trans (addScalar_openings ps x)
  | sample S ih => exact fun ps r h ↦ (ih (ps.sample π).1 (ps.sample π).2 r h).trans (sample_openings ps)
  | grind S ih =>
    intro ps r h
    obtain ⟨ps1, h1, h⟩ := Option.bind_eq_some_iff.mp (show ((ps.grind π Whir.queryGrindingBits).bind fun ps ↦ play π S ps) = some r from h)
    rw [ih _ r h]
    unfold ProverState.grind at h1
    split at h1
    · cases h1
    · obtain rfl := Option.some.inj h1
      rfl
    · obtain rfl := Option.some.inj h1
      rfl
  | _ => intro ps r h; cases h

theorem rounds_openings {s s' : LevelState} {k : Nat} (h : s.rounds π k = some s') : s'.ps.openings = s.ps.openings := by
  obtain ⟨r, h', rfl⟩ := Option.map_eq_some_iff.mp h
  exact play_openings _ _ r h'

theorem commit_openings {s s' : LevelState} {next : Whir.Level} {z : List E} (h : s.commit π next = some (s', z)) : s'.ps.openings = s.ps.openings := by
  obtain ⟨r, h', h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, -⟩ := Prod.mk.inj h
  have h1 := play_openings _ _ r h'
  have h2 : (s.ps.addRoot π (s.tree π next).root).openings = s.ps.openings := by simp only [ProverState.addRoot]
  exact h1.trans h2

/-- **One opening more for each level done.** -/
theorem levelAt_openings {levels : List Whir.Level} {start : LevelState} : ∀ l s, levelAt π levels start l = some s → s.ps.openings.length = start.ps.openings.length + l
  | 0, s, h => by
    obtain rfl := Option.some.inj h
    rfl
  | l + 1, s, h => by
    obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp h
    have h2 := levelAt_openings l s0 h1
    split at h
    · obtain ⟨s1, h4, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨s2, z⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, h6, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
      have h7 := play_openings _ _ _ h6
      show (q.2.openings ++ [_]).length = _
      rw [List.length_append, h7, commit_openings h5, rounds_openings h4, h2]
      rfl
    · cases h

theorem queriesAt_openings {levels : List Whir.Level} {start before s : LevelState} {l : Nat} {z : List E} {qs : List Nat} {lam : E} (h : levelAt π levels start l = some before)
    (hq : queriesAt π levels start l = some (s, z, qs, lam)) : s.ps.openings.length = start.ps.openings.length + l := by
  obtain ⟨⟨s2, z2⟩, h2, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨level', -, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨⟨⟨qs', lam'⟩, ps⟩, h4, hq⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨rfl, -⟩ := Prod.mk.inj hq
  obtain ⟨s1, h5, h2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨next, -, h2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨s0, h6, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain rfl : before = s0 := Option.some.inj (h.symm.trans h6)
  obtain ⟨level'', -, h5⟩ := Option.bind_eq_some_iff.mp h5
  rw [show ({ s2 with ps := ps } : LevelState).ps.openings = s2.ps.openings from play_openings _ _ _ h4, commit_openings h2, rounds_openings h5, levelAt_openings _ _ h]

/-! ## The levels -/

theorem rounds_facts {s s' : LevelState} {k : Nat} (h : s.rounds π k = some s') : s'.mu = s.mu - k ∧ s'.cs = s.cs := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl⟩

theorem commit_facts {s s' : LevelState} {next : Whir.Level} {z : List E} (h : s.commit π next = some (s', z)) :
    s'.mu = s.mu ∧ s'.p = s.p ∧ s'.w = s.w ∧ s'.cs = s.cs ++ [(s.tree π next, 3 * 2 ^ next.fold)] := by
  obtain ⟨r, -, h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, -⟩ := Prod.mk.inj h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem glued_facts {s s' : LevelState} {i : Nat} {z : List E} {qs : List Nat} {lam : E} {ps : ProverState} (h : s.glued i z qs lam ps = some s') : s'.mu = s.mu ∧ s'.p = s.p ∧ s'.cs = s.cs := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, rfl⟩

variable {levels : List Whir.Level} {start before s : LevelState} {l : Nat} {level : Whir.Level} {z : List E} {qs : List Nat} {lam : E}

/-- One tree for each level begun, and no more variables than at the start. -/
theorem levelAt_facts (h0 : start.cs.length = 1) : ∀ l s, levelAt π levels start l = some s → s.cs.length = l + 1 ∧ s.mu ≤ start.mu
  | 0, s, h => by
    obtain rfl := Option.some.inj h
    exact ⟨h0, Nat.le_refl _⟩
  | l + 1, s, h => by
    obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h2, h3⟩ := levelAt_facts h0 l s0 h1
    split at h
    · obtain ⟨s1, h4, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨s2, z⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a1, a2⟩ := rounds_facts h4
      obtain ⟨b1, -, -, b4⟩ := commit_facts h5
      obtain ⟨c1, -, c3⟩ := glued_facts h
      have c1 : s.mu = s2.mu := c1
      have c3 : s.cs = s2.cs := c3
      refine ⟨?_, by omega⟩
      rw [c3, b4, a2, List.length_append, h2]
      rfl
    · cases h

/-- **The tree that level `l ≥ 1` opens** is of the polynomial with which the level starts. -/
theorem tree_at (h0 : start.cs.length = 1) (hl : 1 ≤ l) (h : levelAt π levels start l = some before) (hv : levels[l]? = some level) :
    before.cs[l]? = some (before.tree π level, 3 * 2 ^ level.fold) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h2, -⟩ := levelAt_facts h0 l s0 h1
  split at h
  · rename_i level' next h3 h4
    obtain ⟨s1, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨s2, z⟩, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, a2⟩ := rounds_facts h5
    obtain ⟨b1, b2, -, b4⟩ := commit_facts h6
    obtain ⟨c1, c2, c3⟩ := glued_facts h
    obtain rfl : next = level := Option.some.inj (h4.symm.trans hv)
    have e : before.tree π next = s1.tree π next := by
      unfold LevelState.tree
      rw [show before.mu = s1.mu from c1.trans b1, show before.p = s1.p from c2.trans b2]
    rw [show before.cs = s2.cs from c3, b4, a2, e, List.getElem?_append_right (by omega), h2, Nat.sub_self]
    rfl
  · cases h

/-- **The state at the queries of level `l`**: its variables, its trees with the new one after those of the level's start, the queries' range and their number. -/
theorem queriesAt_facts (h : levelAt π levels start l = some before) (hv : levels[l]? = some level) (hq : queriesAt π levels start l = some (s, z, qs, lam)) :
    s.mu = before.mu - level.fold ∧ (∀ i < before.cs.length, s.cs[i]? = before.cs[i]?) ∧ (∀ q ∈ qs, q < 2 ^ (s.mu + level.logInvRate)) ∧
      (1 ≤ s.mu + level.logInvRate → s.mu + level.logInvRate ≤ 192 → qs.length = level.queries) := by
  obtain ⟨⟨s2, z2⟩, h2, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨level', h3, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain rfl : level = level' := Option.some.inj (hv.symm.trans h3)
  obtain ⟨⟨⟨qs', lam'⟩, ps⟩, h4, hq⟩ := Option.map_eq_some_iff.mp hq
  have hs : { s2 with ps := ps } = s := congrArg (·.1) hq
  have hqs : qs' = qs := congrArg (·.2.2.1) hq
  subst hs hqs
  obtain ⟨s1, h5, h2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨next, -, h2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨b1, -, -, b4⟩ := commit_facts h2
  obtain ⟨s0, h6, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain rfl : before = s0 := Option.some.inj (h.symm.trans h6)
  obtain ⟨level'', h7, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain rfl : level = level'' := Option.some.inj (hv.symm.trans h7)
  obtain ⟨a1, a2⟩ := rounds_facts h5
  obtain ⟨q1, q2⟩ := queries_facts h4
  exact ⟨b1.trans a1, fun i hi ↦ by show s2.cs[i]? = _; rw [b4, a2, List.getElem?_append_left hi], q1, q2⟩

/-! ## The ladder's table -/

/-- What a level after the first has. -/
def laterOk (level : Whir.Level) : Bool := level.fold == 4 && Nat.ble 1 level.logInvRate && Nat.ble level.logInvRate 24 && Nat.ble 1 level.queries && Nat.ble level.queries 1000

theorem ladder_table : ∀ μ < 31, ∀ ρ < 5, ((Whir.ladder μ ρ).getD []).tail.all laterOk = true := by decide +kernel

/-- **The ladder's sizes.** -/
theorem ladder_range {μ ρ : Nat} (h : Whir.ladder μ ρ = some levels) : μ < 31 ∧ 1 ≤ ρ ∧ ρ < 5 := by
  unfold Whir.ladder at h
  split at h
  · rename_i hadm
    obtain ⟨-, h2, h3, h4⟩ := hadm
    have : Whir.maxLogStack = 30 := rfl
    omega
  · cases h

theorem ladder_lengths : ∀ μ < 31, ∀ ρ < 5, ((Whir.ladder μ ρ).getD []).length ≤ 64 := by decide +kernel

/-- There are few levels. -/
theorem ladder_length {μ ρ : Nat} (h : Whir.ladder μ ρ = some levels) : levels.length ≤ 64 := by
  obtain ⟨hμ, -, hρ⟩ := ladder_range h
  have := ladder_lengths μ hμ ρ hρ
  rwa [h] at this

/-- **A level after the first**: four folds, its rate and its queries in small ranges. -/
theorem level_ok {μ ρ : Nat} (h : Whir.ladder μ ρ = some levels) (hl : 1 ≤ l) (hv : levels[l]? = some level) :
    level.fold = 4 ∧ 1 ≤ level.logInvRate ∧ level.logInvRate ≤ 24 ∧ 1 ≤ level.queries ∧ level.queries ≤ 1000 := by
  obtain ⟨hμ, -, hρ⟩ := ladder_range h
  have ht := ladder_table μ hμ ρ hρ
  rw [h] at ht
  have hm : level ∈ levels.tail := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
    refine List.mem_of_getElem? (i := l) ?_
    rw [List.getElem?_tail]
    exact hv
  have := List.all_eq_true.mp ht level hm
  simp only [laterOk, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
  omega

end

end ProverAsm.Model.Whir.Recursive
