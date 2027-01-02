module

public import ProverAsm.Whir.Rec.Rounds.Model
import ProverAsm.Model.Whir.Recursive.Equiv
import NativeProver.Transcript.Bytes
import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Heavy

/-!
# The sizes where a level starts

- `levelAt_sized`: the folded polynomial and the weight have `2 ^ mu` scalars.
- `levelAt_proof`: the proof grows by few bytes in a level.
- `level_start`: both for an admissible ladder, with the variables that are left.
-/

namespace ProverAsm.Whir.Rec.Rounds

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Transcript ProverAsm.Model.Whir.Recursive

section

variable {π : KeccakState → KeccakState} {α β : Type}

/-- The script sends at most `n` scalars, a nonce counted as one, and commits and queries nothing. -/
def Sends : Script α → Nat → Prop
  | .ret _, _ => True
  | .send _ S, n => 0 < n ∧ Sends S (n - 1)
  | .sample S, n => ∀ c, Sends (S c) n
  | .grind S, n => 0 < n ∧ Sends S (n - 1)
  | _, _ => False

theorem Sends.mono : ∀ {S : Script α} {n m : Nat}, Sends S n → n ≤ m → Sends S m
  | .ret _, _, _, _, _ => by unfold Sends; trivial
  | .send _ S, _, _, h, hm => ⟨Nat.lt_of_lt_of_le h.1 hm, Sends.mono (S := S) h.2 (Nat.sub_le_sub_right hm 1)⟩
  | .sample S, _, _, h, hm => fun c ↦ Sends.mono (S := S c) (h c) hm
  | .grind S, _, _, h, hm => ⟨Nat.lt_of_lt_of_le h.1 hm, Sends.mono (S := S) h.2 (Nat.sub_le_sub_right hm 1)⟩
  | .commit _ _, _, _, h, _ => h.elim
  | .query _, _, _, h, _ => h.elim

theorem Sends.bind {g : α → Script β} {m : Nat} (hg : ∀ a, Sends (g a) m) : ∀ {S : Script α} {n : Nat}, Sends S n → Sends (S.bind g) (n + m)
  | .ret a, n, _ => (hg a).mono (Nat.le_add_left _ _)
  | .send _ S, n, h => ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _), by
      have := Sends.bind hg (S := S) h.2
      have h0 := h.1
      rwa [show n - 1 + m = n + m - 1 by omega] at this⟩
  | .sample S, _, h => fun c ↦ Sends.bind hg (S := S c) (h c)
  | .grind S, n, h => ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _), by
      have := Sends.bind hg (S := S) h.2
      have h0 := h.1
      rwa [show n - 1 + m = n + m - 1 by omega] at this⟩
  | .commit _ _, _, h => h.elim
  | .query _, _, h => h.elim

theorem sends_ret (a : α) (n : Nat) : Sends (.ret a) n := by unfold Sends; trivial

theorem sends_list : ∀ xs : List E, Sends (Script.sendList xs) xs.length
  | [] => trivial
  | _ :: xs => ⟨Nat.succ_pos _, sends_list xs⟩

theorem sends_sampleN : ∀ n, Sends (Script.sampleN n) 0
  | 0 => trivial
  | n + 1 => fun _ ↦ Sends.bind (m := 0) (fun _ ↦ sends_ret _ _) (sends_sampleN n)

theorem sends_follow [Inhabited α] {P : VerifierProgram α} (h : Samples P) : Sends (Script.follow P) 0 := by
  induction h with
  | ret a => exact sends_ret _ _
  | sample _ ih => exact fun c ↦ ih c

theorem sends_rounds : ∀ (k : Nat) (st : Array E × Array E), Sends (sumcheckBy prodRound prodFold (List.replicate k none) st) (2 * k)
  | 0, _ => sends_ret _ _
  | k + 1, (w, p) => by
    rw [List.replicate_succ, sumcheckBy_cons, wire_prodRound]
    rw [show 2 * (k + 1) = 2 + 2 * k by omega]
    refine Sends.bind (fun _ ↦ ?_) (sends_list _)
    exact fun _ ↦ Sends.bind (m := 0) (fun _ ↦ sends_ret _ _) (sends_rounds k _)

theorem grind_proof {ps ps' : ProverState} {bits : Nat} (h : ps.grind π bits = some ps') : ps'.proof.length ≤ ps.proof.length + 24 := by
  unfold ProverState.grind at h
  split at h
  · cases h
  · cases h; exact Nat.le_add_right _ _
  · cases h
    simp only [ProverState.send, List.length_append, NativeProver.Transcript.length_toBytes]
    exact Nat.le_refl _

theorem Sends.play : ∀ {S : Script α} {n : Nat}, Sends S n → ∀ {ps : ProverState} {r : α × ProverState}, play π S ps = some r → r.2.proof.length ≤ ps.proof.length + 24 * n
  | .ret a, _, _, ps, r, hr => by cases hr; exact Nat.le_add_right _ _
  | .send x S, n, h, ps, r, hr => by
    have h1 := Sends.play (S := S) h.2 hr
    rw [ProverAsm.Model.Transcript.addScalar_proof, List.length_append, NativeProver.Transcript.length_toBytes] at h1
    have h0 := h.1
    have h1 : r.2.proof.length ≤ ps.proof.length + 24 + 24 * (n - 1) := h1
    omega
  | .sample S, _, h, ps, r, hr => by
    have h1 := Sends.play (S := S _) (h _) hr
    rwa [ProverAsm.Model.Transcript.sample_proof] at h1
  | .grind S, n, h, ps, r, hr => by
    obtain ⟨ps1, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
    have h2 := Sends.play (S := S) h.2 hr
    have h3 := grind_proof h1
    have h0 := h.1
    omega
  | .commit _ _, _, h, _, _, _ => h.elim
  | .query _, _, h, _, _, _ => h.elim

theorem sampleN_length : ∀ (n : Nat) (ps : ProverState) (r : List E × ProverState), play π (Script.sampleN n) ps = some r → r.1.length = n
  | 0, ps, r, h => by cases h; rfl
  | n + 1, ps, r, h => by
    have h : play π ((Script.sampleN n).bind fun xs ↦ .ret (_ :: xs)) _ = some r := h
    rw [play_bind] at h
    obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    cases h2
    exact congrArg (· + 1) (sampleN_length n _ r1 h1)

end

public section

variable {π : KeccakState → KeccakState} {levels : List Whir.Level} {start before s s' : LevelState} {l : Nat} {level next : Whir.Level}

theorem rounds_proof {k : Nat} (h : s.rounds π k = some s') : s'.ps.proof.length ≤ s.ps.proof.length + 48 * k := by
  obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  have := (sends_rounds k (s.w, s.p)).play h1
  show r.2.proof.length ≤ _
  omega

theorem commit_proof {z : List E} (h : s.commit π next = some (s', z)) : s'.ps.proof.length ≤ s.ps.proof.length + 56 := by
  obtain ⟨r, h1, h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, -⟩ := Prod.mk.inj h
  have hs : Sends ((Script.sampleN s.mu).bind fun z ↦ (Script.sendE (dotA s.p (eqTable z))).bind fun _ ↦ .ret z) (0 + 1) := Sends.bind (g := fun z ↦ (Script.sendE (dotA s.p (eqTable z))).bind fun _ ↦ .ret z)
      (fun z ↦ (⟨Nat.one_pos, sends_ret _ _⟩ : Sends (Script.send (dotA s.p (eqTable z)) (.ret z)) 1)) (sends_sampleN _)
  have := hs.play h1
  have e : (s.ps.addRoot π (s.tree π next).root).proof.length = s.ps.proof.length + 32 := by
    show (s.ps.proof ++ digestBytes _).length = _
    rw [List.length_append, NativeProver.Transcript.length_digestBytes]
  show r.2.proof.length ≤ _
  omega

theorem play_point {m : Nat} {g : List E → E} {ps : ProverState} {r : List E × ProverState} (h : play π ((Script.sampleN m).bind fun z ↦ .send (g z) (.ret z)) ps = some r) : r.1.length = m := by
  rw [play_bind] at h
  obtain ⟨r1, h2, h3⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps', h3⟩ : ∃ ps', some (r1.1, ps') = some r := ⟨_, h3⟩
  have h4 : (r1.1, ps') = r := Option.some.inj h3
  have e : r1.1 = r.1 := by rw [← h4]
  exact e ▸ sampleN_length _ _ _ h2

theorem commit_point {z : List E} (h : s.commit π next = some (s', z)) : z.length = s.mu := by
  obtain ⟨r, h1, h⟩ := Option.map_eq_some_iff.mp h
  have e : r.1 = z := (Prod.mk.inj h).2
  rw [← e]
  exact play_point (g := fun z ↦ dotA s.p (eqTable z)) h1

theorem queries_proof {r : (List Nat × E) × ProverState} (h : s.queries π level = some r) : r.2.proof.length ≤ s.ps.proof.length + 24 := by
  have hs : Sends ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ (Script.follow (sampleQueries (s.mu + level.logInvRate) level.queries)).bind fun qs ↦
      Script.sampleE.bind fun lam ↦ .ret (qs, lam)) (1 + (0 + 0)) :=
    Sends.bind (g := fun _ ↦ (Script.follow (sampleQueries (s.mu + level.logInvRate) level.queries)).bind fun qs ↦ Script.sampleE.bind fun lam ↦ .ret (qs, lam))
      (fun _ ↦ Sends.bind (g := fun qs ↦ Script.sampleE.bind fun lam ↦ .ret (qs, lam)) (fun qs ↦ (fun _ ↦ sends_ret _ _ : Sends (Script.sample fun lam ↦ .ret (qs, lam)) 0)) (sends_follow (samples_queries _ _ _)))
      (⟨Nat.one_pos, sends_ret _ _⟩ : Sends (Script.grind (.ret ())) 1)
  exact hs.play h

/-- **The proof at a level's start.** -/
theorem levelAt_proof : ∀ l s, levelAt π levels start l = some s → s.ps.proof.length ≤ start.ps.proof.length + 48 * ((levels.take l).map (·.fold)).sum + 80 * l
  | 0, s, h => by
    obtain rfl := Option.some.inj h
    omega
  | l + 1, s, h => by
    obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp h
    have h2 := levelAt_proof l s0 h1
    split at h
    · rename_i level next hl _
      obtain ⟨s1, h4, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨s2, z⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, h6, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
      have a1 := rounds_proof h4
      have a2 := commit_proof h5
      have a3 : q.2.proof.length ≤ s2.ps.proof.length + 24 := queries_proof h6
      rw [List.take_add_one, hl]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
      show q.2.proof.length ≤ _
      omega
    · cases h

theorem glue_size {lam : E} {w : Array E} {A B : Array E} (ha : A.size = w.size) (hb : B.size = w.size) : (glueTablesA lam w [A, B]).size = w.size := by
  simp [glueTablesA, ha, hb]

/-- **The tables at a level's start.** -/
theorem levelAt_sized (hp : start.p.size = 2 ^ start.mu) (hw : start.w.size = 2 ^ start.mu) :
    ∀ l s, ((levels.take l).map (·.fold)).sum ≤ start.mu → levelAt π levels start l = some s → s.p.size = 2 ^ s.mu ∧ s.w.size = 2 ^ s.mu
  | 0, s, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨hp, hw⟩
  | l + 1, s, hm, h => by
    obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i level next hl _
      rw [List.take_add_one, hl] at hm
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at hm
      have h2 := levelAt_sized hp hw l s0 (by omega) h1
      have hmu := ProverAsm.Whir.Rec.Grind.levelAt_mu l s0 h1
      obtain ⟨s1, h4, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨s2, z⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, h6, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
      have hk : level.fold ≤ s0.mu := by omega
      rw [rounds_eq h2.1 h2.2 hk] at h4
      cases h4
      obtain ⟨b1, b2, b3, -⟩ := roundIter_facts (π := π) h2.1 h2.2 hk
      obtain ⟨c1, c2, c3, -⟩ := commit_facts h5
      have hz := commit_point h5
      have e : s2.mu = s0.mu - level.fold := c1.trans b1
      refine ⟨by show s2.p.size = 2 ^ s2.mu; rw [c2, e, b2], ?_⟩
      show (glueTablesA _ s2.w [_, _]).size = 2 ^ s2.mu
      have hw2 : s2.w.size = 2 ^ s2.mu := by rw [c3, e, b3]
      rw [glue_size ?_ ?_, hw2]
      · rw [size_eqTable, hz, hw2, c1]
      · rw [size_queryTableA, hw2]
    · cases h

end

public section

variable {π : KeccakState → KeccakState} {levels : List Whir.Level} {start before : LevelState} {l : Nat} {level : Whir.Level}

/-- **A level after the first starts** with tables of `2 ^ mu` scalars, more variables than its four folds, and a proof not much longer than at the call. -/
theorem level_start {ρ : Nat} (hl : Whir.ladder start.mu ρ = some levels) (hp : start.p.size = 2 ^ start.mu) (hw : start.w.size = 2 ^ start.mu) (h0 : l ≠ 0) (hv : levels[l]? = some level)
    (h : levelAt π levels start l = some before) :
    before.p.size = 2 ^ before.mu ∧ before.w.size = 2 ^ before.mu ∧ 5 ≤ before.mu ∧ before.mu ≤ 31 ∧ level.fold = 4 ∧ before.ps.proof.length ≤ start.ps.proof.length + 10000 := by
  have f4 := (level_ok hl (by omega) hv).1
  have h1 := (ProverAsm.Whir.Rec.Grind.ladder_sizes hl hv).1
  have h2 := (ladder_range hl).1
  have h3 := ladder_length hl
  have hl1 := (List.getElem?_eq_some_iff.mp hv).1
  rw [ProverAsm.Whir.Rec.Grind.muAfter_eq, List.take_add_one, hv] at h1
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at h1
  have hmu := ProverAsm.Whir.Rec.Grind.levelAt_mu l before h
  have hs := levelAt_sized hp hw l before (by omega) h
  have hpr := levelAt_proof l before h
  exact ⟨hs.1, hs.2, by omega, by omega, f4, by omega⟩

end

#guard_axioms level_start

end ProverAsm.Whir.Rec.Rounds
