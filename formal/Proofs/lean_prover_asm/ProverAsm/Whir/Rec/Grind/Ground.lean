module

public import ProverAsm.Model.Whir.Recursive.LevelAt
import ProverAsm.Heavy

/-!
# No challenge of a `grind` waits at the next `grind`

`grind` asks that no ground challenge waits in the `ProverState`. A script that samples after its last `grind` leaves none.

- `Calm`: a script that only sends and samples keeps that none waits; `Ends`: a script that leaves none, whatever waited.
- `commitAt_ground`, `lastSent_ground`: the states of the recursive prover where the code calls `grind`.
- `ladder_sizes`: each level has a variable left after its folds, at most 1000 queries, and a rate of at most `2^-24`.
-/

namespace ProverAsm.Whir.Rec.Grind

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Transcript ProverAsm.Model.Whir.Recursive

public section

variable {π : KeccakState → KeccakState} {α β : Type}

/-- The script only sends and samples. -/
def Calm {α : Type} : Script α → Prop
  | .ret _ => True
  | .send _ S => Calm S
  | .sample S => ∀ c, Calm (S c)
  | _ => False

/-- The script leaves no ground challenge, whatever waited at its start. -/
def Ends (π : KeccakState → KeccakState) (S : Script α) : Prop := ∀ ps r, play π S ps = some r → r.2.fs.ground = none

/-! What the prover's two moves leave. -/

section
variable (ps : ProverState)

theorem addScalar_fs (x : E) : (ps.addScalar π x).fs = ps.fs.observe π x := by simp only [ProverState.addScalar, ProverState.send]
theorem addScalar_proof (x : E) : (ps.addScalar π x).proof = ps.proof ++ x.toBytes := by simp only [ProverState.addScalar, ProverState.send]
theorem addScalar_openings (x : E) : (ps.addScalar π x).openings = ps.openings := by simp only [ProverState.addScalar, ProverState.send]
theorem sample_fst : (ps.sample π).1 = (ps.fs.sample π).1 := by simp only [ProverState.sample]
theorem sample_fs : (ps.sample π).2.fs = (ps.fs.sample π).2 := by simp only [ProverState.sample]
theorem sample_proof : (ps.sample π).2.proof = ps.proof := by simp only [ProverState.sample]
theorem sample_openings : (ps.sample π).2.openings = ps.openings := by simp only [ProverState.sample]

end

theorem duplex_ground (fs : FsState) : (fs.duplex π).2.ground = fs.ground := by simp only [FsState.duplex]

theorem sample_ground (ps : ProverState) : (ps.sample π).2.fs.ground = none := by
  rw [sample_fs]
  unfold FsState.sample
  split
  · simp only
  · rename_i h
    rw [duplex_ground, h]

theorem addScalar_ground (ps : ProverState) (x : E) : (ps.addScalar π x).fs.ground = ps.fs.ground := by
  rw [addScalar_fs]
  simp only [FsState.observe, FsState.absorb]
  split
  · rw [duplex_ground]
  · rfl

theorem calm_ret (a : α) : Calm (.ret a) := by unfold Calm; trivial

theorem Calm.play : ∀ {S : Script α}, Calm S → ∀ {ps : ProverState} {r : α × ProverState}, ps.fs.ground = none → play π S ps = some r → r.2.fs.ground = none
  | .ret _, _, ps, r, h, hr => by cases hr; exact h
  | .send x S, hS, ps, r, h, hr => Calm.play (S := S) hS ((addScalar_ground ps x).trans h) hr
  | .sample S, hS, ps, r, h, hr => Calm.play (hS _) (sample_ground ps) hr
  | .grind _, hS, _, _, _, _ => hS.elim
  | .commit _ _, hS, _, _, _, _ => hS.elim
  | .query _, hS, _, _, _, _ => hS.elim

theorem Calm.bind {g : α → Script β} (hg : ∀ a, Calm (g a)) : ∀ {S : Script α}, Calm S → Calm (S.bind g)
  | .ret a, _ => hg a
  | .send _ S, hS => Calm.bind hg (S := S) hS
  | .sample _, hS => fun c ↦ Calm.bind hg (hS c)
  | .grind _, hS => hS.elim
  | .commit _ _, hS => hS.elim
  | .query _, hS => hS.elim

theorem ends_sample {S : E → Script α} (h : ∀ c, Calm (S c)) : Ends π (.sample S) := fun ps _ hr ↦ (h _).play (sample_ground ps) hr

theorem Ends.bind {S : Script α} {g : α → Script β} (h : Ends π S) (hg : ∀ a, Calm (g a)) : Ends π (S.bind g) := fun ps r hr ↦ by
  rw [play_bind] at hr
  obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
  exact (hg _).play (h _ _ h1) h2

theorem ends_after {S : Script α} {g : α → Script β} (hg : ∀ a, Ends π (g a)) : Ends π (S.bind g) := fun ps r hr ↦ by
  rw [play_bind] at hr
  obtain ⟨r1, -, h2⟩ := Option.bind_eq_some_iff.mp hr
  exact hg _ _ _ h2

theorem calm_sendList : ∀ xs : List E, Calm (Script.sendList xs)
  | [] => trivial
  | _ :: xs => calm_sendList xs

theorem calm_sampleN : ∀ n, Calm (Script.sampleN n)
  | 0 => trivial
  | n + 1 => fun _ ↦ Calm.bind (fun _ ↦ calm_ret _) (calm_sampleN n)

theorem ends_sampleN {n : Nat} (h : 0 < n) : Ends π (Script.sampleN n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  exact ends_sample fun _ ↦ Calm.bind (fun _ ↦ calm_ret _) (calm_sampleN n)

theorem calm_sumcheck {σ : Type} {round : σ → List E} {fold : σ → E → σ} : ∀ (modes : List (Option E)) (st : σ), Calm (sumcheckBy round fold modes st)
  | [], _ => trivial
  | _ :: modes, _ => by
    refine Calm.bind (fun _ ↦ ?_) (calm_sendList _)
    exact fun _ ↦ Calm.bind (fun _ ↦ calm_ret _) (calm_sumcheck modes _)

theorem ends_sumcheck {σ : Type} {round : σ → List E} {fold : σ → E → σ} {k : Nat} (h : 0 < k) (st : σ) : Ends π (sumcheckBy round fold (List.replicate k none) st) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  exact ends_after fun _ ↦ ends_sample fun c ↦ Calm.bind (fun _ ↦ calm_ret _) (calm_sumcheck _ _)

variable {levels : List Whir.Level} {start s : LevelState} {l : Nat} {level : Whir.Level} {z : List E}

/-- **After the next level's commitment** no ground challenge waits: the out-of-domain point was drawn. -/
theorem commitAt_ground (h : commitAt π levels start l = some (s, z)) (hmu : 0 < s.mu) : s.ps.fs.ground = none := by
  obtain ⟨s1, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, -⟩ := Prod.mk.inj h
  have hmu : 0 < s1.mu := hmu
  exact (ends_sampleN hmu).bind (g := fun z ↦ (Script.sendE (dotA s1.p (eqTable z))).bind fun _ ↦ .ret z) (fun z ↦ calm_ret z) _ _ hr

/-- **After a level's rounds** none waits: they drew their challenges. -/
theorem roundsAt_ground (h : roundsAt π levels start l = some s) (hl : levels[l]? = some level) (hf : 0 < level.fold) : s.ps.fs.ground = none := by
  obtain ⟨s0, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨level', h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl : level = level' := Option.some.inj (hl.symm.trans h2)
  obtain ⟨r1, hr1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ends_sumcheck hf _ _ _ hr1

/-- **After the last polynomial** none waits. -/
theorem lastSent_ground (h : lastSent π levels start l = some s) (hl : levels[l]? = some level) (hf : 0 < level.fold) : s.ps.fs.ground = none := by
  obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (calm_sendList _).play (roundsAt_ground h1 hl hf) hr

/-! ## The sizes of the levels -/

/-- The variables left after the folds of the levels `0` to `l`. -/
def muAfter (μ : Nat) (levels : List Whir.Level) (l : Nat) : Nat := μ - ((levels.take (l + 1)).map (·.fold)).sum

theorem muAfter_eq (μ : Nat) (levels : List Whir.Level) (l : Nat) : muAfter μ levels l = μ - ((levels.take (l + 1)).map (·.fold)).sum := by rw [muAfter]

/-- The checks of one level, `l`, of a ladder on `2^μ` scalars at the rate `2^-ρ`. -/
def levelOk (ρ μ : Nat) (levels : List Whir.Level) (l : Nat) : Bool :=
  Nat.blt 0 (muAfter μ levels l) && levels[l]?.all fun level ↦ Nat.blt 0 level.fold && Nat.blt 0 level.queries && Nat.ble level.queries 1000 && Nat.ble ρ level.logInvRate && Nat.ble level.logInvRate 24

theorem ladder_table : ((List.range 31).all fun μ ↦ (List.range 5).all fun ρ ↦ (List.range ((Whir.ladder μ ρ).getD []).length).all (levelOk ρ μ ((Whir.ladder μ ρ).getD []))) = true := by
  decide +kernel

theorem ladder_some {μ ρ : Nat} (h : Whir.ladder μ ρ = some levels) : μ < 31 ∧ ρ < 5 := by
  unfold Whir.ladder at h
  split at h
  · rename_i ha
    unfold Whir.Admissible at ha
    simp only [Whir.minLogStack, Whir.maxLogStack] at ha
    omega
  · cases h

/-- **The sizes of level `l`** of an admissible ladder. -/
theorem ladder_sizes {μ ρ : Nat} (h : Whir.ladder μ ρ = some levels) (hl : levels[l]? = some level) :
    0 < muAfter μ levels l ∧ 0 < level.fold ∧ 0 < level.queries ∧ level.queries ≤ 1000 ∧ ρ ≤ level.logInvRate ∧ level.logInvRate ≤ 24 := by
  obtain ⟨h1, h2⟩ := ladder_some h
  have ht := List.all_eq_true.mp (List.all_eq_true.mp ladder_table μ (List.mem_range.mpr h1)) ρ (List.mem_range.mpr h2)
  rw [h, Option.getD_some] at ht
  have := List.all_eq_true.mp ht l (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hl).1)
  simp only [levelOk, hl, Option.all_some, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this
  omega

end

#guard_axioms commitAt_ground
#guard_axioms lastSent_ground
#guard_axioms ladder_sizes

end ProverAsm.Whir.Rec.Grind
