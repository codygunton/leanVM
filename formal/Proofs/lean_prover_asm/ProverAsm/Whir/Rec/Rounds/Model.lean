module

public import ProverAsm.Model.Whir.Recursive.LevelFacts
public import ProverAsm.Model.Whir.Recursive.Fold
import ProverAsm.Model.Whir.Recursive.Equiv
import all ProverAsm.Whir.Rec.Grind.Ground
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The rounds of a level, one at a time

- `roundStep`: one round of the model: the message of the folded polynomial and the weight sent, the challenge drawn, both folded. `roundIter`: `j` of them. `rounds_eq`: a level's rounds are `k` of them.
- `levelAt_ground`: no challenge of a `grind` waits where a level after the first starts.
- `levelAt_proof`: the proof grows by few bytes in a level.
-/

namespace ProverAsm.Whir.Rec.Rounds

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Transcript ProverAsm.Model.Whir.Recursive
open ProverAsm.Whir.Rec.Grind (sample_ground addScalar_ground)

@[expose] public section

/-- **One round**: the message sent, the challenge drawn, both tables folded at it. -/
def roundStep (π : KeccakState → KeccakState) (s : LevelState) : LevelState :=
  let msg := msgSum s.p s.w
  let r := ((s.ps.addScalar π msg.u0).addScalar π msg.u2).sample π
  { s with mu := s.mu - 1, w := foldPairsA r.1 s.w, p := foldPairsA r.1 s.p, rs := s.rs ++ [r.1], ps := r.2 }

/-- The state after `j` more rounds. -/
def roundFrom (π : KeccakState → KeccakState) (s : LevelState) : Nat → LevelState
  | 0 => s
  | j + 1 => roundStep π (roundFrom π s j)

/-- The state after `j` rounds of a level. -/
def roundIter (π : KeccakState → KeccakState) (s : LevelState) (j : Nat) : LevelState := roundFrom π { s with rs := [] } j

end

section

variable {π : KeccakState → KeccakState} {α β : Type}

/-- The tables of a state have the size that its `mu` says. -/
def Sized (s : LevelState) : Prop := s.p.size = 2 ^ s.mu ∧ s.w.size = 2 ^ s.mu

theorem Sized.step {s : LevelState} (h : Sized s) (h0 : 0 < s.mu) : Sized (roundStep π s) := by
  have e : 2 ^ s.mu / 2 = 2 ^ (s.mu - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
    rw [hm, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    rfl
  exact ⟨by show (foldPairsA _ s.p).size = _; rw [size_foldPairsA, h.1, e]; rfl, by show (foldPairsA _ s.w).size = _; rw [size_foldPairsA, h.2, e]; rfl⟩

theorem roundFrom_step (s : LevelState) : ∀ k, roundFrom π (roundStep π s) k = roundFrom π s (k + 1)
  | 0 => rfl
  | k + 1 => congrArg (roundStep π) (roundFrom_step s k)

/-- The rounds from a state with the challenges `rs` so far. -/
theorem play_rounds : ∀ (k : Nat) (s : LevelState), Sized s → k ≤ s.mu → ∃ cs, (roundFrom π s k).rs = s.rs ++ cs ∧
    play π (sumcheckBy prodRound prodFold (List.replicate k none) (s.w, s.p)) s.ps = some ((cs, ((roundFrom π s k).w, (roundFrom π s k).p)), (roundFrom π s k).ps) ∧
      (roundFrom π s k).mu = s.mu - k ∧ (roundFrom π s k).cs = s.cs := by
  intro k
  induction k with
  | zero => exact fun s _ _ ↦ ⟨[], (List.append_nil _).symm, rfl, rfl, rfl⟩
  | succ k ih =>
    intro s hs hk
    obtain ⟨cs, h1, h2, h3, h4⟩ := ih (roundStep π s) (hs.step (by omega)) (by show k ≤ s.mu - 1; omega)
    rw [roundFrom_step] at h1 h2 h3 h4
    refine ⟨(((s.ps.addScalar π (msgSum s.p s.w).u0).addScalar π (msgSum s.p s.w).u2).sample π).1 :: cs, ?_, ?_, h3.trans (by show s.mu - 1 - k = _; omega), h4⟩
    · rw [h1]
      show (s.rs ++ [_]) ++ cs = _
      rw [List.append_assoc]
      rfl
    · rw [List.replicate_succ, sumcheckBy_cons, ← msgSum_wire s.p s.w (hs.1.trans hs.2.symm)]
      show play π ((sumcheckBy prodRound prodFold (List.replicate k none) ((roundStep π s).w, (roundStep π s).p)).bind fun r ↦ .ret (_ :: r.1, r.2)) (roundStep π s).ps = _
      rw [play_bind, h2]
      rfl

end

public section

variable {π : KeccakState → KeccakState} {levels : List Whir.Level} {start before s : LevelState} {l : Nat} {level : Whir.Level}

/-- **A level's rounds** are `k` steps, and each has tables of the sizes that its `mu` says. -/
theorem rounds_eq (hp : s.p.size = 2 ^ s.mu) (hw : s.w.size = 2 ^ s.mu) {k : Nat} (hk : k ≤ s.mu) : s.rounds π k = some (roundIter π s k) := by
  obtain ⟨cs, h1, h2, h3, h4⟩ := play_rounds (π := π) k { s with rs := [] } ⟨hp, hw⟩ hk
  have h2 : play π (sumcheckBy prodRound prodFold (List.replicate k none) (s.w, s.p)) s.ps = some ((cs, ((roundIter π s k).w, (roundIter π s k).p)), (roundIter π s k).ps) := h2
  have h1 : (roundIter π s k).rs = cs := h1
  have h3 : (roundIter π s k).mu = s.mu - k := h3
  have h4 : (roundIter π s k).cs = s.cs := h4
  rw [LevelState.rounds, h2, Option.map_some]
  simp only [← h1, ← h3, ← h4]

/-- The sizes after `j` rounds. -/
theorem roundIter_facts (hp : s.p.size = 2 ^ s.mu) (hw : s.w.size = 2 ^ s.mu) : ∀ {j : Nat}, j ≤ s.mu →
    (roundIter π s j).mu = s.mu - j ∧ (roundIter π s j).p.size = 2 ^ (s.mu - j) ∧ (roundIter π s j).w.size = 2 ^ (s.mu - j) ∧ (roundIter π s j).rs.length = j
  | 0, _ => ⟨rfl, hp, hw, rfl⟩
  | j + 1, hj => by
    obtain ⟨h1, h2, h3, h4⟩ := roundIter_facts hp hw (j := j) (by omega)
    have hs := Sized.step (π := π) (s := roundIter π s j) ⟨by rw [h1]; exact h2, by rw [h1]; exact h3⟩ (by omega)
    have e : (roundStep π (roundIter π s j)).mu = s.mu - (j + 1) := by show (roundIter π s j).mu - 1 = _; omega
    refine ⟨e, e ▸ hs.1, e ▸ hs.2, ?_⟩
    show ((roundIter π s j).rs ++ [_]).length = _
    rw [List.length_append, h4]
    rfl

/-- **No challenge of a `grind` waits** where a round starts or ends. -/
theorem roundIter_ground (h : s.ps.fs.ground = none) : ∀ j, (roundIter π s j).ps.fs.ground = none
  | 0 => h
  | _ + 1 => sample_ground _

/-- The bytes of the proof after `j` rounds. -/
theorem roundIter_proof : ∀ j, (roundIter π s j).ps.proof.length = s.ps.proof.length + 48 * j
  | 0 => rfl
  | j + 1 => by
    have ih := roundIter_proof j
    show (ProverState.sample π _).2.proof.length = _
    rw [ProverAsm.Model.Transcript.sample_proof, ProverAsm.Model.Transcript.addScalar_proof, ProverAsm.Model.Transcript.addScalar_proof, List.length_append, List.length_append,
      show (roundFrom π _ j).ps.proof.length = _ from ih,
      NativeProver.Transcript.length_toBytes, NativeProver.Transcript.length_toBytes]
    show s.ps.proof.length + 48 * j + 24 + 24 = _
    omega

theorem roundIter_openings : ∀ j, (roundIter π s j).ps.openings = s.ps.openings
  | 0 => rfl
  | j + 1 => by
    show (ProverState.sample π _).2.openings = _
    rw [ProverAsm.Model.Transcript.sample_openings, ProverAsm.Model.Transcript.addScalar_openings, ProverAsm.Model.Transcript.addScalar_openings]
    exact roundIter_openings j

/-- **At the start of a level after the first** no challenge of a `grind` waits: `λ` was drawn. -/
theorem levelAt_ground (h0 : l ≠ 0) (h : levelAt π levels start l = some before) : before.ps.fs.ground = none := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨s0, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i level' next' _ _
    obtain ⟨s1, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
    show (ProverState.addMerkleOpening _ _).fs.ground = none
    rw [ProverAsm.Model.Transcript.addMerkleOpening_fs]
    have hq : play π ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ (Script.follow (sampleQueries (c.1.mu + level'.logInvRate) level'.queries)).bind fun qs ↦
      Script.sampleE.bind fun lam ↦ .ret (qs, lam)) c.1.ps = some q := hq
    have hE : ProverAsm.Whir.Rec.Grind.Ends π ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ (Script.follow (sampleQueries (c.1.mu + level'.logInvRate) level'.queries)).bind fun qs ↦
      Script.sampleE.bind fun lam ↦ .ret (qs, lam)) := (ProverAsm.Whir.Rec.Grind.ends_after fun _ ↦ ProverAsm.Whir.Rec.Grind.ends_after fun _ ↦ ProverAsm.Whir.Rec.Grind.ends_sample fun _ ↦ ProverAsm.Whir.Rec.Grind.calm_ret _)
    exact hE _ _ hq
  · cases h

end

end ProverAsm.Whir.Rec.Rounds
