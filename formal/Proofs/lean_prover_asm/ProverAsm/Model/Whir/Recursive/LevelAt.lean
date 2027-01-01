module

public import ProverAsm.Model.Transcript.Prover
public import Spec.Prover.Whir
import ProverAsm.Model.Whir.Recursive.Equiv
import ProverAsm.Script.Basic
import ProverAsm.Heavy

/-!
# The honest WHIR prover's state between two levels

`levelAt ℓ` is what the specification's prover `levelsA` (`Spec/Prover/Whir.lean`) holds after `ℓ` levels: the weight, the folded polynomial, the transcript, the
committed trees. It is built from the pieces that `levelsA` is made of: `foldRoundsA`'s rounds, the next level's word `levelWordFast`, the out-of-domain value, the
proof of work, the queries, `glueTablesA`.

**`levelAt_spec`**: it is no second specification. The specification's prover beside the verifier's program `whirLevels`, run from the start, is the same pair run
from `levelAt ℓ` on the levels from `ℓ` on; where `levelAt ℓ` is `none`, the run has no proof, as a search for a nonce failed.
-/

namespace ProverAsm.Model.Whir.Recursive

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Transcript (ProverState proveFrom)

@[expose] public section

/-- **The prover's state at a level**: the variables left `mu`, the weight `w`, the folded polynomial `p`, the challenges `rs` of the rounds since the last
commitment, the transcript `ps` and the trees `cs`, each with its rows' stored words. -/
structure LevelState where
  mu : Nat
  w : Array E
  p : Array E
  rs : List E
  ps : ProverState
  cs : List (Tree × Nat)

variable (π : KeccakState → KeccakState)

/-- **The prover's run of a script that sends, samples and grinds**: its value and the transcript after it, or `none` where a search for a nonce fails (or at a
move of another kind). -/
def play {α : Type} : Script α → ProverState → Option (α × ProverState)
  | .ret a, ps => some (a, ps)
  | .send x S, ps => play S (ps.addScalar π x)
  | .sample S, ps => play (S (ps.sample π).1) (ps.sample π).2
  | .grind S, ps => (ps.grind π Whir.queryGrindingBits).bind fun ps ↦ play S ps
  | _, _ => none

namespace LevelState

variable (s : LevelState)

/-- A level's `k` fold rounds. -/
def rounds (k : Nat) : Option LevelState :=
  (play π (sumcheckBy prodRound prodFold (List.replicate k none) (s.w, s.p)) s.ps).map fun r ↦
    { s with mu := s.mu - k, w := r.1.2.1, p := r.1.2.2, rs := r.1.1, ps := r.2 }

/-- The tree of the folded polynomial's word for the level `next`. -/
def tree (next : Whir.Level) : Tree :=
  Id.run (buildTreeM (m := Id) π (s.mu - next.fold + next.logInvRate) (levelWordFast (s.mu - next.fold) next.fold next.logInvRate s.p))

/-- The next level's commitment, and its out-of-domain value: the state, and the out-of-domain point. -/
def commit (next : Whir.Level) : Option (LevelState × List E) :=
  (play π ((Script.sampleN s.mu).bind fun z ↦ (Script.sendE (dotA s.p (eqTable z))).bind fun _ ↦ .ret z) (s.ps.addRoot π (s.tree π next).root)).map fun r ↦
    ({ s with ps := r.2, cs := s.cs ++ [(s.tree π next, 3 * 2 ^ next.fold)] }, r.1)

/-- The level's proof of work, its queries and `λ`. -/
def queries (level : Whir.Level) : Option ((List Nat × E) × ProverState) :=
  play π ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ (Script.follow (sampleQueries (s.mu + level.logInvRate) level.queries)).bind fun qs ↦
    Script.sampleE.bind fun lam ↦ .ret (qs, lam)) s.ps

/-- The opening of the `i`th tree at the queries, and the two claims glued into the weight. -/
def glued (i : Nat) (z : List E) (qs : List Nat) (lam : E) (ps : ProverState) : Option LevelState :=
  s.cs[i]?.map fun t ↦ { s with
    w := glueTablesA lam s.w [eqTable z, queryTableA s.mu qs (powers lam qs.length)]
    ps := ps.addMerkleOpening (t.1.openingBytes t.2 qs) }

end LevelState

/-- **The prover's state after `ℓ` levels**, from `start`. -/
def levelAt (levels : List Whir.Level) (start : LevelState) : Nat → Option LevelState
  | 0 => some start
  | i + 1 => (levelAt levels start i).bind fun s ↦ match levels[i]?, levels[i + 1]? with
    | some level, some next =>
      (s.rounds π level.fold).bind fun s ↦ (s.commit π next).bind fun c ↦ (c.1.queries π level).bind fun q ↦ c.1.glued i c.2 q.1.1 q.1.2 q.2
    | _, _ => none

/-- The state after the rounds of level `l`. -/
def roundsAt (levels : List Whir.Level) (start : LevelState) (l : Nat) : Option LevelState :=
  (levelAt π levels start l).bind fun s ↦ levels[l]?.bind fun level ↦ s.rounds π level.fold

/-- The state after the next level's commitment and its out-of-domain value, in level `l`, and the out-of-domain point: where the code calls `grind`. -/
def commitAt (levels : List Whir.Level) (start : LevelState) (l : Nat) : Option (LevelState × List E) :=
  (roundsAt π levels start l).bind fun s ↦ levels[l + 1]?.bind fun next ↦ s.commit π next

end

/-! ## The specification's run passes through it -/

public section

/-- A program and a script with the same moves (send, sample, grind), their values related by `R`. -/
inductive Lock {α β : Type} (R : α → β → Prop) : VerifierProgram α → Script β → Prop
  | ret {a b} : R a b → Lock R (.ret a) (.ret b)
  | read {k x S} : Lock R (k x) S → Lock R (.read k) (.send x S)
  | sample {k S} : (∀ c, Lock R (k c) (S c)) → Lock R (.sample k) (.sample S)
  | grind {k S} : Lock R k S → Lock R (.grind Whir.queryGrindingBits k) (.grind S)

namespace Lock

variable {π : KeccakState → KeccakState} {α β α' β' γ δ : Type} {R : α → β → Prop} {R' : α' → β' → Prop}

theorem bind {P : VerifierProgram α} {S : Script β} {f : α → VerifierProgram α'} {g : β → Script β'} (h : Lock R P S) (hf : ∀ a b, R a b → Lock R' (f a) (g b)) :
    Lock R' (P.bind f) (S.bind g) := by
  induction h with
  | ret h => exact hf _ _ h
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih

/-- **The run of the pair, then the rest.** -/
theorem run {P : VerifierProgram α} {S : Script β} (h : Lock R P S) (f : α → VerifierProgram γ) (g : β → Script δ) (ps : ProverState) (cs : List (Tree × Nat)) :
    (play π S ps = none ∧ proveFrom π (P.bind f) (some (S.bind g)) ps cs = none) ∨
      ∃ a b ps', play π S ps = some (b, ps') ∧ R a b ∧ proveFrom π (P.bind f) (some (S.bind g)) ps cs = proveFrom π (f a) (some (g b)) ps' cs := by
  induction h generalizing ps with
  | ret h => exact .inr ⟨_, _, _, rfl, h, rfl⟩
  | read _ ih => exact ih _
  | sample _ ih => exact ih _ _
  | @grind k S _ ih =>
    show (((ps.grind π Whir.queryGrindingBits).bind fun ps ↦ play π S ps) = none ∧
        (match ps.grind π Whir.queryGrindingBits with | none => none | some ps => proveFrom π (k.bind f) (some (S.bind g)) ps cs) = none) ∨
      ∃ a b ps', ((ps.grind π Whir.queryGrindingBits).bind fun ps ↦ play π S ps) = some (b, ps') ∧ R a b ∧
        (match ps.grind π Whir.queryGrindingBits with | none => none | some ps => proveFrom π (k.bind f) (some (S.bind g)) ps cs) = proveFrom π (f a) (some (g b)) ps' cs
    cases ps.grind π Whir.queryGrindingBits with
    | none => exact .inl ⟨rfl, rfl⟩
    | some ps => exact ih ps

end Lock

/-! ### The pieces -/

theorem lock_rounds : ∀ (k : Nat) (claim : E) (st : Array E × Array E), Lock (fun (a : List E × E) (b : List E × (Array E × Array E)) ↦ a.1 = b.1 ∧ b.1.length = k)
    (sumcheck claim 3 (List.replicate k none)) (sumcheckBy prodRound prodFold (List.replicate k none) st)
  | 0, _, _ => .ret ⟨rfl, rfl⟩
  | k + 1, claim, st => by
    obtain ⟨w, p⟩ := st
    have h : wire none (prodRound (w, p)) = [(wire none (prodRound (w, p))).getD 0 0, (wire none (prodRound (w, p))).getD 1 0] := by rw [wire_prodRound]; rfl
    rw [List.replicate_succ, sumcheckBy_cons, h]
    refine .read (.read (.sample fun c ↦ ?_))
    refine (lock_rounds k _ _).bind fun a b hab ↦ .ret ⟨?_, ?_⟩
    · show c :: a.1 = c :: b.1
      rw [hab.1]
    · show b.1.length + 1 = k + 1
      rw [hab.2]

theorem lock_sampleN : ∀ n : Nat, Lock (fun (a b : List E) ↦ a = b) (VerifierProgram.sampleChallenges n) (Script.sampleN n)
  | 0 => .ret rfl
  | n + 1 => .sample fun c ↦ (lock_sampleN n).bind fun _ _ h ↦ .ret (congrArg (c :: ·) h)

/-- A program that only samples. -/
inductive Samples {α : Type} : VerifierProgram α → Prop
  | ret (a) : Samples (.ret a)
  | sample {k} : (∀ c, Samples (k c)) → Samples (.sample k)

theorem Samples.bind {α β : Type} {P : VerifierProgram α} {f : α → VerifierProgram β} (h : Samples P) (hf : ∀ a, Samples (f a)) : Samples (P.bind f) := by
  induction h with
  | ret a => exact hf a
  | sample _ ih => exact .sample ih

theorem Samples.lock {α : Type} [Inhabited α] {P : VerifierProgram α} (h : Samples P) : Lock Eq P (Script.follow P) := by
  induction h with
  | ret a => exact .ret rfl
  | sample _ ih => exact .sample ih

theorem samples_queries (depth : Nat) : ∀ fuel n, Samples (sampleQueriesAux depth fuel n)
  | 0, _ => .ret _
  | fuel + 1, n => by
    unfold sampleQueriesAux
    split
    · exact .ret _
    · exact .sample fun c ↦ (samples_queries depth fuel _).bind fun _ ↦ .ret _

theorem lock_grind : Lock (fun (_ : Unit) (_ : Unit) ↦ True) (VerifierProgram.grindProofOfWork Whir.queryGrindingBits) (Script.grindBits Whir.queryGrindingBits) := .grind (.ret trivial)

/-! ### Where a level's state is `none` -/

section

variable {π : KeccakState → KeccakState}

/-- **The rounds and the commitment have no failure**: a level's state is `none` only where a search for a nonce failed. -/
theorem commitAt_isSome {levels : List Whir.Level} {start : LevelState} {l : Nat} (hl : l + 1 < levels.length) (h : (levelAt π levels start l).isSome) :
    (roundsAt π levels start l).isSome ∧ (commitAt π levels start l).isSome := by
  have hs : ∀ (n : Nat) (ps : ProverState) (x : List E → E), (play π ((Script.sampleN n).bind fun z ↦ (Script.sendE (x z)).bind fun _ ↦ .ret z) ps).isSome := by
    intro n
    have : ∀ (n : Nat) (ps : ProverState) (x : List E → E) (f : List E → List E),
        (play π ((Script.sampleN n).bind fun z ↦ (Script.sendE (x z)).bind fun _ ↦ .ret (f z)) ps).isSome := by
      intro n
      induction n with
      | zero => intro ps x f; rfl
      | succ n ih => intro ps x f; rw [Script.sampleN_succ_bind]; exact ih _ (fun xs ↦ x (_ :: xs)) fun xs ↦ f (_ :: xs)
    exact fun ps x ↦ this n ps x id
  have hr : ∀ (k : Nat) (st : Array E × Array E) (ps : ProverState), (play π (sumcheckBy prodRound prodFold (List.replicate k none) st) ps).isSome := by
    have key : ∀ (k : Nat) (st : Array E × Array E) (ps : ProverState) (f : List E × (Array E × Array E) → List E × (Array E × Array E)),
        (play π ((sumcheckBy prodRound prodFold (List.replicate k none) st).bind fun r ↦ .ret (f r)) ps).isSome := by
      intro k
      induction k with
      | zero => intro st ps f; rfl
      | succ k ih =>
        rintro ⟨w, p⟩ ps f
        have h : wire none (prodRound (w, p)) = [(wire none (prodRound (w, p))).getD 0 0, (wire none (prodRound (w, p))).getD 1 0] := by rw [wire_prodRound]; rfl
        rw [List.replicate_succ, sumcheckBy_cons, h]
        simp only [Script.sendList, Script.bind, Script.sampleE, play, Script.bind_assoc]
        exact ih _ _ fun r ↦ f (_ :: r.1, r.2)
    intro k st ps
    have := key k st ps id
    rwa [show (fun r : List E × (Array E × Array E) ↦ Script.ret (id r)) = Script.ret from rfl, Script.bind_ret] at this
  obtain ⟨s, h⟩ := Option.isSome_iff_exists.mp h
  have h1 : roundsAt π levels start l = s.rounds π levels[l].fold := by rw [roundsAt, h, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : (roundsAt π levels start l).isSome := by rw [h1, LevelState.rounds, Option.isSome_map]; exact hr _ _ _
  refine ⟨h2, ?_⟩
  obtain ⟨s', h3⟩ := Option.isSome_iff_exists.mp h2
  rw [commitAt, h3, List.getElem?_eq_getElem hl]
  show (s'.commit π levels[l + 1]).isSome
  rw [LevelState.commit, Option.isSome_map]
  exact hs _ _ fun z ↦ dotA s'.p (eqTable z)

end

/-! ### A level -/

/-- The verifier's program of a level that is not the last. -/
theorem whirLevels_cons (logN lf : Nat) (B : List E → E) (i : Nat) (level next : Whir.Level) (rest : List Whir.Level) (v : WhirState) :
    whirLevels logN lf B i (level :: next :: rest) v = (sumcheck v.claim 3 (List.replicate level.fold none)).bind fun ac ↦
      let v' : WhirState := { v with claim := ac.2, alphas := v.alphas ++ ac.1 }
      let mu := logN - v'.alphas.length
      (VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)).bind fun _ ↦
      (VerifierProgram.sampleChallenges mu).bind fun z ↦ VerifierProgram.readScalar.bind fun y ↦
      (VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦ (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦
      VerifierProgram.sampleChallenge.bind fun lam ↦ (VerifierProgram.queryOpenings i qs).bind fun words ↦
        whirLevels logN lf B (i + 1) (next :: rest) (glueLevel v' lam mu z y qs (powers lam qs.length)
          (sumE (List.zipWith (fun row queryWeight ↦ queryWeight * foldRow ((fun row : List K ↦ if i = 0 then row.reverse.map ofK else extRow row) row) ac.1) words (powers lam qs.length)))) := rfl

/-- The specification's prover of such a level, after its rounds. -/
private theorem afterFolds_cons (mu : Nat) (level next : Whir.Level) (rest : List Whir.Level) (w p : Array E) :
    afterFolds mu level (next :: rest) w p = (Script.commitS (levelWordFast (mu - next.fold) next.fold next.logInvRate p)).bind fun _ ↦
      (Script.sampleN mu).bind fun z ↦ (Script.sendE (dotA p (eqTable z))).bind fun _ ↦
      (Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ (Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind fun qs ↦
      Script.sampleE.bind fun lam ↦ Script.queryS.bind fun _ ↦
        levelsA mu (next :: rest) (glueTablesA lam w [eqTable z, queryTableA mu qs (powers lam qs.length)]) p := rfl

variable {π : KeccakState → KeccakState}

theorem run_commit {α β : Type} (ht wd row : Nat) (word : Word) (f : Unit → VerifierProgram α) (g : Unit → Script β) (ps : ProverState) (cs : List (Tree × Nat)) :
    proveFrom π ((VerifierProgram.readCommitment ht wd row).bind f) (some ((Script.commitS word).bind g)) ps cs =
      proveFrom π (f ()) (some (g ())) (ps.addRoot π (Id.run (buildTreeM (m := Id) π ht word)).root) (cs ++ [(Id.run (buildTreeM (m := Id) π ht word), row)]) := rfl

theorem run_query {α β : Type} (i : Nat) (qs : List Nat) (f : List (List K) → VerifierProgram α) (g : List (List K) → Script β) (ps : ProverState) {cs : List (Tree × Nat)}
    {t : Tree × Nat} (h : cs[i]? = some t) :
    proveFrom π ((VerifierProgram.queryOpenings i qs).bind f) (some (Script.queryS.bind g)) ps cs =
      proveFrom π (f (qs.map fun q ↦ t.1.word (q % 2 ^ t.1.height))) (some (g (qs.map fun q ↦ t.1.word (q % 2 ^ t.1.height)))) (ps.addMerkleOpening (t.1.openingBytes t.2 qs)) cs := by
  show proveFrom π (.query i qs fun r ↦ f r) (some (.query fun r ↦ g r)) ps cs = _
  rw [proveFrom, h]
  rfl

/-- **One level of the specification's run is one step of `levelAt`.** -/
theorem level_step {logN lf : Nat} {B : List E → E} {i : Nat} {level next : Whir.Level} {rest : List Whir.Level} {v : WhirState} {s : LevelState}
    (hmu : s.mu = logN - v.alphas.length) (hcs : s.cs.length = i + 1) :
    let run := proveFrom π (whirLevels logN lf B i (level :: next :: rest) v) (some (levelsA s.mu (level :: next :: rest) s.w s.p)) s.ps s.cs
    let nxt := (s.rounds π level.fold).bind fun s ↦ (s.commit π next).bind fun c ↦ (c.1.queries π level).bind fun q ↦ c.1.glued i c.2 q.1.1 q.1.2 q.2
    (nxt = none ∧ run = none) ∨ ∃ s' v', nxt = some s' ∧ s'.mu = logN - v'.alphas.length ∧ s'.cs.length = i + 2 ∧
      run = proveFrom π (whirLevels logN lf B (i + 1) (next :: rest) v') (some (levelsA s'.mu (next :: rest) s'.w s'.p)) s'.ps s'.cs := by
  intro run nxt
  have hrun : run = proveFrom π (whirLevels logN lf B i (level :: next :: rest) v) (some (levelsA s.mu (level :: next :: rest) s.w s.p)) s.ps s.cs := rfl
  have hto : nxt = (s.rounds π level.fold).bind fun s ↦ (s.commit π next).bind fun c ↦ (c.1.queries π level).bind fun q ↦ c.1.glued i c.2 q.1.1 q.1.2 q.2 := rfl
  clear_value run nxt
  rw [whirLevels_cons, levelsA_cons, foldRoundsA, Script.bind_assoc] at hrun
  rcases (lock_rounds level.fold v.claim (s.w, s.p)).run (π := π) _ _ s.ps s.cs with ⟨h1, h2⟩ | ⟨ac, ⟨rs, w1, p1⟩, ps1, h1, ⟨hrs, hlen⟩, h2⟩
  · exact .inl ⟨by rw [hto, LevelState.rounds, h1]; rfl, hrun.trans h2⟩
  have hrun := hrun.trans h2
  have hmu' : logN - (v.alphas ++ ac.1).length = s.mu - level.fold := by
    rw [List.length_append, hrs]; simp only at hlen ⊢; omega
  simp only [hmu'] at hrun
  rw [LevelState.rounds, h1, Option.map_some, Option.bind_some] at hto
  simp only at hto
  set mu := s.mu - level.fold with hmudef
  -- the commitment
  set tree := Id.run (buildTreeM (m := Id) π (mu - next.fold + next.logInvRate) (levelWordFast (mu - next.fold) next.fold next.logInvRate p1)) with htree
  simp only [ProverAsm.Script.ret_bind, afterFolds_cons, levelHeight, run_commit, ← htree] at hrun
  have hc : LevelState.commit π { s with mu := mu, w := w1, p := p1, rs := rs, ps := ps1 } next =
      (play π ((Script.sampleN mu).bind fun z ↦ (Script.sendE (dotA p1 (eqTable z))).bind fun _ ↦ .ret z) (ps1.addRoot π tree.root)).map fun r ↦
        ({ mu := mu, w := w1, p := p1, rs := rs, ps := r.2, cs := s.cs ++ [(tree, 3 * 2 ^ next.fold)] }, r.1) := rfl
  rw [hc] at hto
  have L1 : Lock (fun (a : List E × E) (b : List E) ↦ a.1 = b) ((VerifierProgram.sampleChallenges mu).bind fun z ↦ VerifierProgram.readScalar.bind fun y ↦ .ret (z, y))
      ((Script.sampleN mu).bind fun z ↦ (Script.sendE (dotA p1 (eqTable z))).bind fun _ ↦ .ret z) :=
    (lock_sampleN mu).bind fun a b h ↦ .read (.ret h)
  have hrun := hrun.trans (by rw [show ∀ (f : List E → E → VerifierProgram Unit), ((VerifierProgram.sampleChallenges mu).bind fun z ↦ VerifierProgram.readScalar.bind fun y ↦ f z y) =
      ((VerifierProgram.sampleChallenges mu).bind fun z ↦ VerifierProgram.readScalar.bind fun y ↦ .ret (z, y)).bind fun zy ↦ f zy.1 zy.2 from fun f ↦ by
        rw [Script.vbind_assoc]; rfl, show ∀ (g : List E → Script Unit), ((Script.sampleN mu).bind fun z ↦ (Script.sendE (dotA p1 (eqTable z))).bind fun _ ↦ g z) =
      ((Script.sampleN mu).bind fun z ↦ (Script.sendE (dotA p1 (eqTable z))).bind fun _ ↦ .ret z).bind g from fun g ↦ by rw [Script.bind_assoc]; rfl])
  rcases L1.run (π := π) _ _ (ps1.addRoot π tree.root) (s.cs ++ [(tree, 3 * 2 ^ next.fold)]) with ⟨h3, h4⟩ | ⟨⟨z', y⟩, z, ps2, h3, hz, h4⟩
  · exact .inl ⟨by rw [hto, h3]; rfl, hrun.trans h4⟩
  have hrun := hrun.trans h4
  obtain rfl : z' = z := hz
  rw [h3, Option.map_some, Option.bind_some] at hto
  simp only at hto hrun
  -- the proof of work, the queries, `λ`
  have L2 : Lock (fun (a b : List Nat × E) ↦ a = b)
      ((VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦ (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦ VerifierProgram.sampleChallenge.bind fun lam ↦ .ret (qs, lam))
      ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ (Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind fun qs ↦ Script.sampleE.bind fun lam ↦ .ret (qs, lam)) :=
    lock_grind.bind fun _ _ _ ↦ (samples_queries _ _ _).lock.bind fun a b h ↦ by subst h; exact .sample fun c ↦ .ret rfl
  have hrun := hrun.trans (by rw [show ∀ (f : List Nat → E → VerifierProgram Unit), ((VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦
        (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦ VerifierProgram.sampleChallenge.bind fun lam ↦ f qs lam) =
      ((VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦ (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦
        VerifierProgram.sampleChallenge.bind fun lam ↦ .ret (qs, lam)).bind fun q ↦ f q.1 q.2 from fun f ↦ by simp only [Script.vbind_assoc]; rfl,
    show ∀ (g : List Nat → E → Script Unit), ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦
        (Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind fun qs ↦ Script.sampleE.bind fun lam ↦ g qs lam) =
      ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ (Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind fun qs ↦
        Script.sampleE.bind fun lam ↦ .ret (qs, lam)).bind fun q ↦ g q.1 q.2 from fun g ↦ by simp only [Script.bind_assoc]; rfl])
  rcases L2.run (π := π) _ _ ps2 (s.cs ++ [(tree, 3 * 2 ^ next.fold)]) with ⟨h5, h6⟩ | ⟨q', ⟨qs, lam⟩, ps3, h5, hq, h6⟩
  · exact .inl ⟨by rw [hto]; show ((LevelState.queries π _ level).bind _) = none; rw [LevelState.queries, h5]; rfl, hrun.trans h6⟩
  have hrun := hrun.trans h6
  subst hq
  rw [LevelState.queries, h5, Option.bind_some] at hto
  simp only at hto hrun
  -- the opening
  have hi : i < (s.cs ++ [(tree, 3 * 2 ^ next.fold)]).length := by rw [List.length_append]; omega
  have hget : (s.cs ++ [(tree, 3 * 2 ^ next.fold)])[i]? = some (s.cs ++ [(tree, 3 * 2 ^ next.fold)])[i] := List.getElem?_eq_getElem hi
  rw [LevelState.glued, hget, Option.map_some] at hto
  rw [run_query _ _ _ _ _ hget] at hrun
  refine .inr ⟨_, ?xst, hto, ?xmu, ?xcs, ?xrun⟩
  case xrun => exact hrun
  case xmu =>
    show mu = logN - (v.alphas ++ ac.1).length
    rw [hmu']
  case xcs =>
    show (s.cs ++ [_]).length = i + 2
    rw [List.length_append, hcs]
    rfl

/-- **The state after `ℓ` levels is that of the specification's run.** From a start with the stack's tree, for each level `ℓ` of the ladder: the specification's
prover beside the verifier's program gives what the same pair gives from `levelAt ℓ` on the levels that are left; and no proof where `levelAt ℓ` is `none`. -/
theorem levelAt_spec {logN lf : Nat} {B : List E → E} {levels : List Whir.Level} {v : WhirState} {start : LevelState} (hmu : start.mu = logN - v.alphas.length)
    (hcs : start.cs.length = 1) : ∀ l, l < levels.length →
      let run := proveFrom π (whirLevels logN lf B 0 levels v) (some (levelsA start.mu levels start.w start.p)) start.ps start.cs
      match levelAt π levels start l with
      | none => run = none
      | some s => ∃ v' : WhirState, s.mu = logN - v'.alphas.length ∧ s.cs.length = l + 1 ∧
          run = proveFrom π (whirLevels logN lf B l (levels.drop l) v') (some (levelsA s.mu (levels.drop l) s.w s.p)) s.ps s.cs
  | 0, _ => ⟨v, hmu, hcs, rfl⟩
  | l + 1, hl => by
    have ih := levelAt_spec (lf := lf) (B := B) (levels := levels) hmu hcs l (by omega)
    intro run
    dsimp only at ih
    rw [levelAt]
    cases h : levelAt π levels start l with
    | none => rw [h] at ih; exact ih
    | some s =>
      rw [h] at ih
      obtain ⟨v', h1, h2, h3⟩ := ih
      have hd : levels.drop l = levels[l] :: levels[l + 1] :: levels.drop (l + 2) := by
        rw [List.drop_eq_getElem_cons (by omega : l < levels.length), List.drop_eq_getElem_cons hl]
      have hd' : levels.drop (l + 1) = levels[l + 1] :: levels.drop (l + 2) := List.drop_eq_getElem_cons hl
      rw [hd] at h3
      rw [Option.bind_some, List.getElem?_eq_getElem (by omega : l < levels.length), List.getElem?_eq_getElem hl]
      dsimp only
      rcases level_step (π := π) (lf := lf) (B := B) (level := levels[l]) (next := levels[l + 1]) (rest := levels.drop (l + 2)) h1 h2 with ⟨h4, h5⟩ | ⟨s', v'', h4, h5, h6, h7⟩
      · rw [h4]; exact h3.trans h5
      · rw [h4, hd']; exact ⟨v'', h5, h6, h3.trans h7⟩

/-- **The search for a nonce fails in level `j`**: the specification's prover comes to the level's proof of work, and no nonce passes it. -/
@[expose] def NoNonceAt (π : KeccakState → KeccakState) (levels : List Whir.Level) (start : LevelState) (j : Nat) : Prop :=
  ∃ s z, commitAt π levels start j = some (s, z) ∧ s.ps.grind π Whir.queryGrindingBits = none

section

variable {π : KeccakState → KeccakState}

theorem levelAt_succ {levels : List Whir.Level} {start : LevelState} {i : Nat} (hi : i + 1 < levels.length) :
    levelAt π levels start (i + 1) = (commitAt π levels start i).bind fun c ↦ (c.1.queries π levels[i]).bind fun q ↦ c.1.glued i c.2 q.1.1 q.1.2 q.2 := by
  rw [levelAt, commitAt, roundsAt]
  cases levelAt π levels start i with
  | none => rfl
  | some s =>
    rw [Option.bind_some, Option.bind_some, List.getElem?_eq_getElem (by omega : i < levels.length), List.getElem?_eq_getElem hi]
    dsimp only
    rw [Option.bind_some]
    cases s.rounds π levels[i].fold <;> rfl

/-- The trees at level `l`: the stack's, and one for each level done. -/
theorem levelAt_trees {levels : List Whir.Level} {start : LevelState} (hcs : start.cs.length = 1) : ∀ l s, levelAt π levels start l = some s → s.cs.length = l + 1
  | 0, s, h => by cases h; exact hcs
  | l + 1, s, h => by
    rw [levelAt] at h
    obtain ⟨s0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    have ih := levelAt_trees hcs l s0 h0
    split at h
    · obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c, h2, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
      show (s0.cs ++ [_]).length = l + 1 + 1
      rw [List.length_append, ih]; rfl
    · cases h

theorem commitAt_trees {levels : List Whir.Level} {start : LevelState} (hcs : start.cs.length = 1) {l : Nat} {c : LevelState × List E} (h : commitAt π levels start l = some c) : c.1.cs.length = l + 2 := by
  rw [commitAt, roundsAt] at h
  obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s0, h0, h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  show (s0.cs ++ [_]).length = l + 2
  rw [List.length_append, levelAt_trees hcs l s0 h0]; rfl

theorem play_samples {α β : Type} [Inhabited α] {P : VerifierProgram α} (h : Samples P) (g : α → Script β) (hg : ∀ a ps, (play π (g a) ps).isSome) (ps : ProverState) :
    (play π ((Script.follow P).bind g) ps).isSome := by
  induction h generalizing ps with
  | ret a => exact hg a ps
  | sample _ ih => exact ih _ _

/-- The queries of a level fail only where its search for a nonce does. -/
theorem queries_none {s : LevelState} {level : Whir.Level} : s.queries π level = none ↔ s.ps.grind π Whir.queryGrindingBits = none := by
  show ((s.ps.grind π Whir.queryGrindingBits).bind fun ps ↦ play π ((Script.follow (sampleQueries (s.mu + level.logInvRate) level.queries)).bind fun qs ↦ Script.sampleE.bind fun lam ↦ .ret (qs, lam)) ps) = none ↔ _
  cases s.ps.grind π Whir.queryGrindingBits with
  | none => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | some ps =>
    have := play_samples (π := π) (samples_queries (s.mu + level.logInvRate) level.queries level.queries) (fun qs ↦ Script.sampleE.bind fun lam ↦ .ret (qs, lam)) (fun _ _ ↦ rfl) ps
    exact ⟨fun h ↦ absurd h (Option.isSome_iff_ne_none.mp this), fun h ↦ by cases h⟩

/-- **`none` means one thing**: in the ladder, the state after `l` levels is `none` exactly when the search for a nonce failed in an earlier level. -/
theorem levelAt_eq_none {levels : List Whir.Level} {start : LevelState} (hcs : start.cs.length = 1) : ∀ l, l < levels.length →
    (levelAt π levels start l = none ↔ ∃ j < l, NoNonceAt π levels start j)
  | 0, _ => ⟨fun h ↦ (by cases h), fun ⟨_, h, _⟩ ↦ absurd h (Nat.not_lt_zero _)⟩
  | l + 1, hl => by
    have ih := levelAt_eq_none (levels := levels) hcs l (by omega)
    rw [levelAt_succ hl]
    cases hc : commitAt π levels start l with
    | none =>
      have h0 : levelAt π levels start l = none := by
        by_contra hne
        have := (commitAt_isSome (π := π) hl (Option.isSome_iff_ne_none.mpr hne)).2
        rw [hc] at this; cases this
      obtain ⟨j, hj, hn⟩ := ih.mp h0
      exact ⟨fun _ ↦ ⟨j, by omega, hn⟩, fun _ ↦ rfl⟩
    | some c =>
      have h0 : ¬ ∃ j < l, NoNonceAt π levels start j := by
        rw [← ih]
        intro h
        rw [commitAt, roundsAt, h] at hc; cases hc
      have hq := queries_none (π := π) (s := c.1) (level := levels[l])
      have hlen := commitAt_trees (π := π) hcs hc
      rw [Option.bind_some]
      constructor
      · intro h
        refine ⟨l, by omega, c.1, c.2, hc, hq.mp ?_⟩
        cases h1 : c.1.queries π levels[l] with
        | none => rfl
        | some q =>
          rw [h1, Option.bind_some, LevelState.glued, List.getElem?_eq_getElem (by omega : l < c.1.cs.length)] at h
          cases h
      · rintro ⟨j, hj, hn⟩
        have hjl : j = l := by
          by_contra hne
          exact h0 ⟨j, by omega, hn⟩
        subst hjl
        obtain ⟨s, z, h1, h2⟩ := hn
        rw [hc] at h1
        cases h1
        rw [hq.mpr h2]; rfl

/-- The same of the place where level `l` calls `grind`. -/
theorem commitAt_eq_none {levels : List Whir.Level} {start : LevelState} (hcs : start.cs.length = 1) {l : Nat} (hl : l + 1 < levels.length) :
    commitAt π levels start l = none ↔ ∃ j < l, NoNonceAt π levels start j := by
  rw [← levelAt_eq_none hcs l (by omega)]
  constructor
  · intro h
    by_contra hne
    have := (commitAt_isSome (π := π) hl (Option.isSome_iff_ne_none.mpr hne)).2
    rw [h] at this; cases this
  · intro h
    rw [commitAt, roundsAt, h]; rfl

end

#guard_axioms levelAt_spec
#guard_axioms levelAt_eq_none
#guard_axioms commitAt_eq_none

end

end ProverAsm.Model.Whir.Recursive
