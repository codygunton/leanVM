module

public import ProverAsm.Whir.Rec.Rounds.Sizes
public import ProverAsm.Whir.Rec.Grind.Ground
import ProverAsm.Whir.Rec.Grind.Levels
import all ProverAsm.Whir.Rec.Rounds.Sizes
import ProverAsm.Heavy

/-!
# The last level's sumcheck: the model

`lastOpened_facts`: the sizes, the sponge and the proof's length at the start of the last level's sumcheck. `finalAt_eq`: the transcript at the prover's end is that of the rounds (`roundIter`).
-/

namespace ProverAsm.Whir.Rec.Tail

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover ProverAsm.Model.Transcript ProverAsm.Model.Whir.Recursive ProverAsm.Whir.Rec.Rounds ProverAsm.Whir.Rec.Grind

public section

variable {α : Type} {π : KeccakState → KeccakState} {levels : List Whir.Level} {start before s : LevelState} {l : Nat} {level : Whir.Level} {qs : List Nat}

/-- After a program that samples, no challenge of a `grind` waits, unless it samples nothing. -/
theorem follow_ground [Inhabited α] {P : VerifierProgram α} (h : Samples P) : ∀ {ps : ProverState} {r : α × ProverState}, (∀ a, P ≠ .ret a) ∨ ps.fs.ground = none → play π (Script.follow P) ps = some r → r.2.fs.ground = none := by
  induction h with
  | ret a =>
    intro ps r h hr
    cases hr
    exact h.elim (fun h ↦ absurd rfl (h a)) id
  | sample _ ih => exact fun {ps r} _ hr ↦ ih _ (.inr (sample_ground ps)) hr

/-- **The state at the start of the last level's sumcheck.** -/
theorem lastOpened_facts {ρ : Nat} (hl : Whir.ladder start.mu ρ = some levels) (hp : start.p.size = 2 ^ start.mu) (hw : start.w.size = 2 ^ start.mu) (h0 : l ≠ 0) (hv : levels[l]? = some level)
    (hb : levelAt π levels start l = some before) (h : lastOpened π levels start l = some (s, qs)) :
    s.p.size = 2 ^ s.mu ∧ s.w.size = 2 ^ s.mu ∧ 0 < s.mu ∧ s.mu < 31 ∧ s.ps.fs.ground = none ∧ s.ps.proof.length ≤ start.ps.proof.length + 2 ^ 40 := by
  obtain ⟨⟨s2, qs2⟩, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s3, ho, h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨s1, h1, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨level', h2, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain rfl : level = level' := Option.some.inj (hv.symm.trans h2)
  obtain ⟨⟨qs3, ps⟩, h3, hq⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  obtain ⟨s0, h4, h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨r, h5, rfl⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨z0, z1, -, z3, -⟩ := roundsAt_sizes h4 hl hv
  obtain ⟨p1, p2, p3, -, p5, p6⟩ := level_start hl hp hw h0 hv hb
  have h4 : before.rounds π level.fold = some s0 := by
    unfold roundsAt at h4
    rw [hb, Option.bind_some, hv, Option.bind_some] at h4
    exact h4
  rw [p5, rounds_eq p1 p2 (by omega)] at h4
  obtain rfl := Option.some.inj h4
  obtain ⟨f1, f2, f3, -⟩ := roundIter_facts (π := π) p1 p2 (j := 4) (by omega)
  have l1 := roundIter_proof (π := π) (s := before) 4
  have l2 := (sends_list (roundIter π before 4).p.toList).play h5
  obtain ⟨ps1, h6, h7⟩ := Option.bind_eq_some_iff.mp (show ((r.2.grind π Whir.queryGrindingBits).bind fun ps1 ↦ play π (Script.follow (sampleQueries ((roundIter π before 4).mu + level.logInvRate) level.queries)) ps1) = some (qs3, ps) from h3)
  have l3 := grind_proof h6
  have l4 := (sends_follow (samples_queries _ _ _)).play h7
  have e : 2 ^ (before.mu - 4) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlen : (roundIter π before 4).p.toList.length = 2 ^ (before.mu - 4) := by rw [Array.length_toList, f2]
  refine ⟨by rw [← f1] at f2; exact f2, by rw [← f1] at f3; exact f3, z0, z1, ?_, ?_⟩
  · refine follow_ground (samples_queries _ _ _) (.inl fun a ha ↦ ?_) h7
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt z3)
    rw [hc, sampleQueriesAux, ite_eq_right (Nat.succ_ne_zero c)] at ha
    have ha : (VerifierProgram.sample _ : VerifierProgram (List Nat)) = .ret a := ha
    cases ha
  · show ps.proof.length ≤ _
    have l4 : ps.proof.length ≤ ps1.proof.length + 24 * 0 := l4
    rw [hlen] at l2
    omega

/-- **The transcript at the prover's end.** -/
theorem finalAt_eq (hi : l + 1 = levels.length) (h : lastOpened π levels start l = some (s, qs)) (hp : s.p.size = 2 ^ s.mu) (hw : s.w.size = 2 ^ s.mu) : finalAt π levels start = some (roundIter π s s.mu).ps := by
  unfold finalAt
  rw [show levels.length - 1 = l by omega, h, Option.bind_some]
  obtain ⟨r, h2, h3⟩ := Option.map_eq_some_iff.mp (rounds_eq (π := π) hp hw (Nat.le_refl _))
  unfold foldRoundsA
  rw [play_bind, h2, ← h3]
  rfl

end

end ProverAsm.Whir.Rec.Tail

#guard_axioms ProverAsm.Whir.Rec.Tail.lastOpened_facts
#guard_axioms ProverAsm.Whir.Rec.Tail.finalAt_eq
