module

public import ProverAsm.Model.Transcript.Prover
public import Spec.Prover.Whir
public import Bridge.ProverAsm.Statement.Whir.Follows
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

/-- The state after the proof of work, the queries and `λ` of level `l`: the state, the out-of-domain point, the queries, `λ`. -/
def queriesAt (levels : List Whir.Level) (start : LevelState) (l : Nat) : Option (LevelState × List E × List Nat × E) :=
  (commitAt π levels start l).bind fun c ↦ levels[l]?.bind fun level ↦ (c.1.queries π level).map fun q ↦ ({ c.1 with ps := q.2 }, c.2, q.1.1, q.1.2)

/-- The opening of the `i`th tree at the queries `qs`, added to the transcript. -/
def LevelState.opened (s : LevelState) (i : Nat) (qs : List Nat) : Option LevelState := s.cs[i]?.map fun t ↦ { s with ps := s.ps.addMerkleOpening (t.1.openingBytes t.2 qs) }

/-- The state after the openings of level `l`. -/
def openedAt (levels : List Whir.Level) (start : LevelState) (l : Nat) : Option (LevelState × List E × List Nat × E) :=
  (queriesAt π levels start l).bind fun q ↦ (q.1.opened l q.2.2.1).map fun s ↦ (s, q.2)

/-- **The last level, `l`, where it calls `grind`**: after its rounds it sends the folded polynomial. -/
def lastSent (levels : List Whir.Level) (start : LevelState) (l : Nat) : Option LevelState :=
  (roundsAt π levels start l).bind fun s ↦ (play π (Script.sendList s.p.toList) s.ps).map fun r ↦ { s with ps := r.2 }

/-- The last level after its proof of work and its queries: the state and the queries. -/
def lastQueries (levels : List Whir.Level) (start : LevelState) (l : Nat) : Option (LevelState × List Nat) :=
  (lastSent π levels start l).bind fun s ↦ levels[l]?.bind fun level ↦
    (play π ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ Script.follow (sampleQueries (s.mu + level.logInvRate) level.queries)) s.ps).map fun q ↦ ({ s with ps := q.2 }, q.1)

/-- The last level after its openings. -/
def lastOpened (levels : List Whir.Level) (start : LevelState) (l : Nat) : Option (LevelState × List Nat) :=
  (lastQueries π levels start l).bind fun q ↦ (q.1.opened l q.2).map fun s ↦ (s, q.2)

/-- **The transcript at the prover's end**: after the last level's tail, a sumcheck of the folded polynomial's variables. -/
def finalAt (levels : List Whir.Level) (start : LevelState) : Option ProverState :=
  (lastOpened π levels start (levels.length - 1)).bind fun q ↦ (play π (foldRoundsA q.1.mu q.1.w q.1.p) q.1.ps).map (·.2)

end

/-! ## The specification's run passes through it -/

public section

/-- **The run of a program beside a script**: from the program `P`, the script `S`, the prover's state and the trees to the same four after some of their moves. Each move is `proveFrom`'s. -/
inductive Moves (π : KeccakState → KeccakState) {α β : Type} :
    VerifierProgram α → Script β → ProverState → List (Tree × Nat) → VerifierProgram α → Script β → ProverState → List (Tree × Nat) → Prop
  | refl {P S ps cs} : Moves π P S ps cs P S ps cs
  | read {k x S ps cs P' S' ps' cs'} : Moves π (k x) S (ps.addScalar π x) cs P' S' ps' cs' → Moves π (.read k) (.send x S) ps cs P' S' ps' cs'
  | sample {k S ps cs P' S' ps' cs'} : Moves π (k (ps.sample π).1) (S (ps.sample π).1) (ps.sample π).2 cs P' S' ps' cs' → Moves π (.sample k) (.sample S) ps cs P' S' ps' cs'
  | grind {bits k S ps ps1 cs P' S' ps' cs'} : 0 < bits ∧ bits < 64 → ps.grind π bits = some ps1 → Moves π k S ps1 cs P' S' ps' cs' → Moves π (.grind bits k) (.grind S) ps cs P' S' ps' cs'
  | commit {ht wd row k w S ps cs P' S' ps' cs'} :
      Moves π k S (ps.addRoot π (Id.run (buildTreeM (m := Id) π ht w)).root) (cs ++ [(Id.run (buildTreeM (m := Id) π ht w), row)]) P' S' ps' cs' → Moves π (.commit ht wd row k) (.commit w S) ps cs P' S' ps' cs'
  | query {i qs k S ps cs t P' S' ps' cs'} : cs[i]? = some t →
      Moves π (k (qs.map fun q ↦ t.1.word (q % 2 ^ t.1.height))) (S (qs.map fun q ↦ t.1.word (q % 2 ^ t.1.height))) (ps.addMerkleOpening (t.1.openingBytes t.2 qs)) cs P' S' ps' cs' →
      Moves π (.query i qs k) (.query S) ps cs P' S' ps' cs'

/-- **The run stops at a search for a nonce that finds none.** -/
def Halts (π : KeccakState → KeccakState) {α β : Type} (P : VerifierProgram α) (S : Script β) (ps : ProverState) (cs : List (Tree × Nat)) : Prop :=
  ∃ k S' ps' cs', Moves π P S ps cs (.grind Whir.queryGrindingBits k) (.grind S') ps' cs' ∧ ps'.grind π Whir.queryGrindingBits = none

section

variable {π : KeccakState → KeccakState} {α β : Type} {P P' P'' : VerifierProgram α} {S S' S'' : Script β} {ps ps' ps'' : ProverState} {cs cs' cs'' : List (Tree × Nat)}

theorem Moves.trans (h : Moves π P S ps cs P' S' ps' cs') (h' : Moves π P' S' ps' cs' P'' S'' ps'' cs'') : Moves π P S ps cs P'' S'' ps'' cs'' := by
  induction h with
  | refl => exact h'
  | read _ ih => exact .read (ih h')
  | sample _ ih => exact .sample (ih h')
  | grind hb h _ ih => exact .grind hb h (ih h')
  | commit _ ih => exact .commit (ih h')
  | query h _ ih => exact .query h (ih h')

theorem Moves.halts (h : Moves π P S ps cs P' S' ps' cs') (h' : Halts π P' S' ps' cs') : Halts π P S ps cs :=
  let ⟨k, T, q, c, hm, hn⟩ := h'
  ⟨k, T, q, c, h.trans hm, hn⟩

/-- **The run's result does not change along its moves.** -/
theorem Moves.run (h : Moves π P S ps cs P' S' ps' cs') : proveFrom π P (some S) ps cs = proveFrom π P' (some S') ps' cs' := by
  induction h with
  | refl => rfl
  | read _ ih => exact ih
  | sample _ ih => exact ih
  | grind _ h _ ih => rw [proveFrom, h]; exact ih
  | commit _ ih => exact ih
  | query h _ ih => rw [proveFrom, h]; exact ih

/-- A run that stops there has no proof. -/
theorem Halts.run (h : Halts π P S ps cs) : proveFrom π P (some S) ps cs = none := by
  obtain ⟨k, T, q, c, hm, hn⟩ := h
  rw [hm.run, proveFrom, hn]

end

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
    (play π S ps = none ∧ Halts π (P.bind f) (S.bind g) ps cs) ∨
      ∃ a b ps', play π S ps = some (b, ps') ∧ R a b ∧ Moves π (P.bind f) (S.bind g) ps cs (f a) (g b) ps' cs := by
  induction h generalizing ps with
  | ret h => exact .inr ⟨_, _, _, rfl, h, .refl⟩
  | read _ ih => exact (ih _).imp (fun h ↦ ⟨h.1, (Moves.read .refl).halts h.2⟩) fun ⟨a, b, ps', h1, h2, h3⟩ ↦ ⟨a, b, ps', h1, h2, .read h3⟩
  | sample _ ih => exact (ih _ _).imp (fun h ↦ ⟨h.1, (Moves.sample .refl).halts h.2⟩) fun ⟨a, b, ps', h1, h2, h3⟩ ↦ ⟨a, b, ps', h1, h2, .sample h3⟩
  | @grind k S _ ih =>
    cases hg : ps.grind π Whir.queryGrindingBits with
    | none => exact .inl ⟨by show ((ps.grind π Whir.queryGrindingBits).bind fun ps ↦ play π S ps) = none; rw [hg]; rfl, _, _, _, _, .refl, hg⟩
    | some ps1 =>
      have hp : play π (.grind S) ps = play π S ps1 := by show ((ps.grind π Whir.queryGrindingBits).bind fun ps ↦ play π S ps) = _; rw [hg]; rfl
      rw [hp]
      exact (ih ps1).imp (fun h ↦ ⟨h.1, (Moves.grind (by decide) hg .refl).halts h.2⟩) fun ⟨a, b, ps', h1, h2, h3⟩ ↦ ⟨a, b, ps', h1, h2, .grind (by decide) hg h3⟩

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
    Moves π ((VerifierProgram.readCommitment ht wd row).bind f) ((Script.commitS word).bind g) ps cs
      (f ()) (g ()) (ps.addRoot π (Id.run (buildTreeM (m := Id) π ht word)).root) (cs ++ [(Id.run (buildTreeM (m := Id) π ht word), row)]) := .commit .refl

theorem run_query {α β : Type} (i : Nat) (qs : List Nat) (f : List (List K) → VerifierProgram α) (g : List (List K) → Script β) (ps : ProverState) {cs : List (Tree × Nat)}
    {t : Tree × Nat} (h : cs[i]? = some t) :
    Moves π ((VerifierProgram.queryOpenings i qs).bind f) (Script.queryS.bind g) ps cs
      (f (qs.map fun q ↦ t.1.word (q % 2 ^ t.1.height))) (g (qs.map fun q ↦ t.1.word (q % 2 ^ t.1.height))) (ps.addMerkleOpening (t.1.openingBytes t.2 qs)) cs := .query h .refl

/-- **One level of the specification's run is one step of `levelAt`.** -/
theorem level_step {logN lf : Nat} {B : List E → E} {i : Nat} {level next : Whir.Level} {rest : List Whir.Level} {v : WhirState} {s : LevelState}
    (hmu : s.mu = logN - v.alphas.length) (hcs : s.cs.length = i + 1) :
    let P := whirLevels logN lf B i (level :: next :: rest) v
    let S := levelsA s.mu (level :: next :: rest) s.w s.p
    let nxt := (s.rounds π level.fold).bind fun s ↦ (s.commit π next).bind fun c ↦ (c.1.queries π level).bind fun q ↦ c.1.glued i c.2 q.1.1 q.1.2 q.2
    (nxt = none ∧ Halts π P S s.ps s.cs) ∨ ∃ s' v', nxt = some s' ∧ s'.mu = logN - v'.alphas.length ∧ s'.cs.length = i + 2 ∧
      Moves π P S s.ps s.cs (whirLevels logN lf B (i + 1) (next :: rest) v') (levelsA s'.mu (next :: rest) s'.w s'.p) s'.ps s'.cs := by
  intro P S nxt
  have hrun : Moves π P S s.ps s.cs (whirLevels logN lf B i (level :: next :: rest) v) (levelsA s.mu (level :: next :: rest) s.w s.p) s.ps s.cs := .refl
  have hto : nxt = (s.rounds π level.fold).bind fun s ↦ (s.commit π next).bind fun c ↦ (c.1.queries π level).bind fun q ↦ c.1.glued i c.2 q.1.1 q.1.2 q.2 := rfl
  clear_value P S nxt
  rw [whirLevels_cons, levelsA_cons, foldRoundsA, Script.bind_assoc] at hrun
  rcases (lock_rounds level.fold v.claim (s.w, s.p)).run (π := π) _ _ s.ps s.cs with ⟨h1, h2⟩ | ⟨ac, ⟨rs, w1, p1⟩, ps1, h1, ⟨hrs, hlen⟩, h2⟩
  · exact .inl ⟨by rw [hto, LevelState.rounds, h1]; rfl, hrun.halts h2⟩
  have hrun := hrun.trans h2
  have hmu' : logN - (v.alphas ++ ac.1).length = s.mu - level.fold := by
    rw [List.length_append, hrs]; simp only at hlen ⊢; omega
  simp only [hmu'] at hrun
  rw [LevelState.rounds, h1, Option.map_some, Option.bind_some] at hto
  simp only at hto
  set mu := s.mu - level.fold with hmudef
  -- the commitment
  set tree := Id.run (buildTreeM (m := Id) π (mu - next.fold + next.logInvRate) (levelWordFast (mu - next.fold) next.fold next.logInvRate p1)) with htree
  simp only [ProverAsm.Script.ret_bind, afterFolds_cons, levelHeight] at hrun
  have hrun := hrun.trans (run_commit _ _ _ _ _ _ _ _)
  rw [← htree] at hrun
  have hc : LevelState.commit π { s with mu := mu, w := w1, p := p1, rs := rs, ps := ps1 } next =
      (play π ((Script.sampleN mu).bind fun z ↦ (Script.sendE (dotA p1 (eqTable z))).bind fun _ ↦ .ret z) (ps1.addRoot π tree.root)).map fun r ↦
        ({ mu := mu, w := w1, p := p1, rs := rs, ps := r.2, cs := s.cs ++ [(tree, 3 * 2 ^ next.fold)] }, r.1) := rfl
  rw [hc] at hto
  have L1 : Lock (fun (a : List E × E) (b : List E) ↦ a.1 = b) ((VerifierProgram.sampleChallenges mu).bind fun z ↦ VerifierProgram.readScalar.bind fun y ↦ .ret (z, y))
      ((Script.sampleN mu).bind fun z ↦ (Script.sendE (dotA p1 (eqTable z))).bind fun _ ↦ .ret z) :=
    (lock_sampleN mu).bind fun a b h ↦ .read (.ret h)
  rw [show ∀ (f : List E → E → VerifierProgram Unit), ((VerifierProgram.sampleChallenges mu).bind fun z ↦ VerifierProgram.readScalar.bind fun y ↦ f z y) =
      ((VerifierProgram.sampleChallenges mu).bind fun z ↦ VerifierProgram.readScalar.bind fun y ↦ .ret (z, y)).bind fun zy ↦ f zy.1 zy.2 from fun f ↦ by
        rw [Script.vbind_assoc]; rfl, show ∀ (g : List E → Script Unit), ((Script.sampleN mu).bind fun z ↦ (Script.sendE (dotA p1 (eqTable z))).bind fun _ ↦ g z) =
      ((Script.sampleN mu).bind fun z ↦ (Script.sendE (dotA p1 (eqTable z))).bind fun _ ↦ .ret z).bind g from fun g ↦ by rw [Script.bind_assoc]; rfl] at hrun
  rcases L1.run (π := π) _ _ (ps1.addRoot π tree.root) (s.cs ++ [(tree, 3 * 2 ^ next.fold)]) with ⟨h3, h4⟩ | ⟨⟨z', y⟩, z, ps2, h3, hz, h4⟩
  · exact .inl ⟨by rw [hto, h3]; rfl, hrun.halts h4⟩
  have hrun := hrun.trans h4
  obtain rfl : z' = z := hz
  rw [h3, Option.map_some, Option.bind_some] at hto
  simp only at hto hrun
  -- the proof of work, the queries, `λ`
  have L2 : Lock (fun (a b : List Nat × E) ↦ a = b)
      ((VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦ (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦ VerifierProgram.sampleChallenge.bind fun lam ↦ .ret (qs, lam))
      ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ (Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind fun qs ↦ Script.sampleE.bind fun lam ↦ .ret (qs, lam)) :=
    lock_grind.bind fun _ _ _ ↦ (samples_queries _ _ _).lock.bind fun a b h ↦ by subst h; exact .sample fun c ↦ .ret rfl
  rw [show ∀ (f : List Nat → E → VerifierProgram Unit), ((VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦
        (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦ VerifierProgram.sampleChallenge.bind fun lam ↦ f qs lam) =
      ((VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦ (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦
        VerifierProgram.sampleChallenge.bind fun lam ↦ .ret (qs, lam)).bind fun q ↦ f q.1 q.2 from fun f ↦ by simp only [Script.vbind_assoc]; rfl,
    show ∀ (g : List Nat → E → Script Unit), ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦
        (Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind fun qs ↦ Script.sampleE.bind fun lam ↦ g qs lam) =
      ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ (Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind fun qs ↦
        Script.sampleE.bind fun lam ↦ .ret (qs, lam)).bind fun q ↦ g q.1 q.2 from fun g ↦ by simp only [Script.bind_assoc]; rfl] at hrun
  rcases L2.run (π := π) _ _ ps2 (s.cs ++ [(tree, 3 * 2 ^ next.fold)]) with ⟨h5, h6⟩ | ⟨q', ⟨qs, lam⟩, ps3, h5, hq, h6⟩
  · exact .inl ⟨by rw [hto]; show ((LevelState.queries π _ level).bind _) = none; rw [LevelState.queries, h5]; rfl, hrun.halts h6⟩
  have hrun := hrun.trans h6
  subst hq
  rw [LevelState.queries, h5, Option.bind_some] at hto
  simp only at hto hrun
  -- the opening
  have hi : i < (s.cs ++ [(tree, 3 * 2 ^ next.fold)]).length := by rw [List.length_append]; omega
  have hget : (s.cs ++ [(tree, 3 * 2 ^ next.fold)])[i]? = some (s.cs ++ [(tree, 3 * 2 ^ next.fold)])[i] := List.getElem?_eq_getElem hi
  rw [LevelState.glued, hget, Option.map_some] at hto
  have hrun := hrun.trans (run_query _ _ _ _ _ hget)
  refine .inr ⟨_, ?xst, hto, ?xmu, ?xcs, ?xrun⟩
  case xrun => exact hrun
  case xmu =>
    show mu = logN - (v.alphas ++ ac.1).length
    rw [hmu']
  case xcs =>
    show (s.cs ++ [_]).length = i + 2
    rw [List.length_append, hcs]
    rfl

/-- **The state after `l` levels is that of the specification's run.** From a start with the stack's tree, for each level `l` of the ladder: the run of the specification's prover beside the
verifier's program comes to the same two at level `l`, in the state `levelAt l`; or it stops at a search that finds no nonce, where `levelAt l` is `none`. -/
theorem levelAt_moves {logN lf : Nat} {B : List E → E} {levels : List Whir.Level} {v : WhirState} {start : LevelState} (hmu : start.mu = logN - v.alphas.length)
    (hcs : start.cs.length = 1) : ∀ l, l < levels.length →
      let P := whirLevels logN lf B 0 levels v
      let S := levelsA start.mu levels start.w start.p
      match levelAt π levels start l with
      | none => Halts π P S start.ps start.cs
      | some s => ∃ v' : WhirState, s.mu = logN - v'.alphas.length ∧ s.cs.length = l + 1 ∧
          Moves π P S start.ps start.cs (whirLevels logN lf B l (levels.drop l) v') (levelsA s.mu (levels.drop l) s.w s.p) s.ps s.cs
  | 0, _ => ⟨v, hmu, hcs, .refl⟩
  | l + 1, hl => by
    have ih := levelAt_moves (lf := lf) (B := B) (levels := levels) hmu hcs l (by omega)
    intro P S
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
      · rw [h4]; exact h3.halts h5
      · rw [h4, hd']; exact ⟨v'', h5, h6, h3.trans h7⟩

/-- **The same on the run's result**: from `levelAt l` on the levels that are left it is the result from the start; where `levelAt l` is `none`, there is no proof. -/
theorem levelAt_spec {logN lf : Nat} {B : List E → E} {levels : List Whir.Level} {v : WhirState} {start : LevelState} (hmu : start.mu = logN - v.alphas.length)
    (hcs : start.cs.length = 1) {l : Nat} (hl : l < levels.length) :
    let run := proveFrom π (whirLevels logN lf B 0 levels v) (some (levelsA start.mu levels start.w start.p)) start.ps start.cs
    match levelAt π levels start l with
    | none => run = none
    | some s => ∃ v' : WhirState, s.mu = logN - v'.alphas.length ∧ s.cs.length = l + 1 ∧
        run = proveFrom π (whirLevels logN lf B l (levels.drop l) v') (some (levelsA s.mu (levels.drop l) s.w s.p)) s.ps s.cs := by
  have h := levelAt_moves (π := π) (lf := lf) (B := B) hmu hcs l hl
  dsimp only at h ⊢
  cases hx : levelAt π levels start l with
  | none => rw [hx] at h; exact h.run
  | some s => rw [hx] at h; exact let ⟨v', h1, h2, h3⟩ := h; ⟨v', h1, h2, h3.run⟩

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

/-! ### The last level -/

section

open ProverAsm.Statement.Whir (FollowsWith Accepts)
open ProverAsm.Model.Transcript (Holds)

variable {α β : Type}

section

variable {π : KeccakState → KeccakState}

theorem play_bind {α β : Type} (g : α → Script β) : ∀ (S : Script α) (ps : ProverState), play π (S.bind g) ps = (play π S ps).bind fun r ↦ play π (g r.1) r.2
  | .ret _, _ => rfl
  | .send _ S, _ => play_bind g S _
  | .sample S, _ => play_bind g (S _) _
  | .grind S, ps => by
    show (ps.grind π Whir.queryGrindingBits).bind (fun ps ↦ play π (S.bind g) ps) = ((ps.grind π Whir.queryGrindingBits).bind fun ps ↦ play π S ps).bind _
    cases ps.grind π Whir.queryGrindingBits with
    | none => rfl
    | some ps => exact play_bind g S ps
  | .commit _ _, _ => rfl
  | .query _, _ => rfl

theorem rounds_isSome : ∀ (k : Nat) (st : Array E × Array E) (ps : ProverState), (play π (sumcheckBy prodRound prodFold (List.replicate k none) st) ps).isSome
  | 0, _, _ => rfl
  | k + 1, (w, p), ps => by
    have h : wire none (prodRound (w, p)) = [(wire none (prodRound (w, p))).getD 0 0, (wire none (prodRound (w, p))).getD 1 0] := by rw [wire_prodRound]; rfl
    rw [List.replicate_succ, sumcheckBy_cons, h]
    show (play π ((sumcheckBy prodRound prodFold (List.replicate k none) _).bind fun r ↦ .ret (_ :: r.1, r.2)) _).isSome
    rw [play_bind]
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (rounds_isSome k _ _)
    rw [hr]; rfl

/-- The folded polynomial's size after `k` rounds. -/
theorem rounds_size : ∀ (k m : Nat) (w p : Array E) (ps : ProverState), p.size = 2 ^ m → k ≤ m →
    ∀ r, play π (sumcheckBy prodRound prodFold (List.replicate k none) (w, p)) ps = some r → r.1.2.2.size = 2 ^ (m - k)
  | 0, m, _, _, _, hp, _, _, h => by cases h; exact hp
  | k + 1, m, w, p, ps, hp, hk, r, h => by
    have hw : wire none (prodRound (w, p)) = [(wire none (prodRound (w, p))).getD 0 0, (wire none (prodRound (w, p))).getD 1 0] := by rw [wire_prodRound]; rfl
    rw [List.replicate_succ, sumcheckBy_cons, hw] at h
    have h : play π ((sumcheckBy prodRound prodFold (List.replicate k none) (prodFold (w, p) _)).bind fun r ↦ .ret (_ :: r.1, r.2)) _ = some r := h
    rw [play_bind] at h
    obtain ⟨r', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    cases h2
    have := rounds_size k (m - 1) _ _ _ (by rw [size_foldPairsA, hp, two_pow_div_two (by omega)]) (by omega) r' h1
    rw [this]; congr 1; omega

end

/-- **Acceptance passes along the moves.** -/
theorem Moves.accepts {P P' : VerifierProgram α} {S S' : Script β} {ps ps' : ProverState} {cs cs' : List (Tree × Nat)} (h : Moves keccakF1600 P S ps cs P' S' ps' cs') :
    ∀ {sp : Sponge}, Holds ps.fs sp → Accepts P (some S) sp cs → ∃ sp', Holds ps'.fs sp' ∧ Accepts P' (some S') sp' cs' := by
  induction h with
  | refl => exact fun h1 h2 ↦ ⟨_, h1, h2⟩
  | read _ ih => exact fun h1 h2 ↦ ih (by rw [ProverAsm.Model.Transcript.addScalar_fs]; exact ProverAsm.Model.Transcript.holds_observe _ h1 _) h2.2
  | sample _ ih =>
    intro sp h1 h2
    have hs := ProverAsm.Model.Transcript.holds_sample keccakF1600 h1
    refine ih (sp := (ProverAsm.Statement.Transcript.sampled sp).2) (by rw [ProverAsm.Model.Transcript.sample_fs]; exact hs.2) ?_
    have := h2.2
    rw [ProverAsm.Model.Transcript.sample_fst, hs.1]
    exact this
  | @grind bits k S ps ps1 cs _ _ _ _ hb hg _ ih =>
    intro sp h1 h2
    rw [ProverAsm.Model.Transcript.grind_of_pos' _ _ hb.1] at hg
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hg
    have he := ProverAsm.Model.Transcript.grindNonce_eq keccakF1600 h1 hb.2
    rw [hn] at he
    exact ih (ProverAsm.Model.Transcript.holds_absorbNonce keccakF1600 h1 n.toUInt64) (h2.2 _ he.symm)
  | commit _ ih =>
    exact fun h1 h2 ↦ ih (by rw [ProverAsm.Model.Transcript.addRoot_fs]; exact ProverAsm.Model.Transcript.holds_observe _ (ProverAsm.Model.Transcript.holds_observe _ h1 _) _) h2.2
  | query hq _ ih =>
    intro sp h1 h2
    obtain ⟨-, t, ht, h2⟩ := h2
    rw [hq] at ht
    cases ht
    exact ih (by rw [ProverAsm.Model.Transcript.addMerkleOpening_fs]; exact h1) h2

theorem lock_readScalars : ∀ xs : List E, Lock (fun (a : List E) (_ : Unit) ↦ a = xs) (VerifierProgram.readScalars xs.length) (Script.sendList xs)
  | [] => .ret rfl
  | x :: xs => .read ((lock_readScalars xs).bind (S := Script.sendList xs) (g := fun _ ↦ .ret ()) (R' := fun (a : List E) (_ : Unit) ↦ a = x :: xs) (fun _ _ h ↦ .ret (congrArg (x :: ·) h)) |> fun h ↦ by rwa [Script.bind_ret_unit] at h)

private theorem afterFolds_last (mu : Nat) (level : Whir.Level) (w p : Array E) :
    afterFolds mu level [] w p = (Script.sendList p.toList).bind fun _ ↦ (Script.grindBits Whir.queryGrindingBits).bind fun _ ↦
      (Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind fun _ ↦ Script.queryS.bind fun _ ↦ (foldRoundsA mu w p).bind fun _ ↦ .ret () := rfl


/-- The verifier's check of the last level's opened rows against the folded polynomial. -/
@[expose] def lastRows (logN i : Nat) (v : WhirState) (al folded : List E) (qs : List Nat) (words : List (List K)) : Prop :=
  ((List.zip qs words).all fun (query, row) ↦ LeanVM.Protocol.Verifier.foldRow (if i = 0 then row.reverse.map ofK else extRow row) al =
    novelEval folded (subspaceAt (logN - (v.alphas ++ al).length) (K.ofBits query))) = true

/-- The verifier's last check, of the weight at the terminal point. -/
@[expose] def lastValue (lf : Nat) (B : List E → E) (v : WhirState) (al folded tail : List E) (claim : E) : Prop :=
  (v.glued.foldl (fun weight glued ↦ weight + glued.scalar * glued.weightAt (((v.alphas ++ al) ++ tail).drop glued.foldStart))
    (B (((v.alphas ++ al) ++ tail).drop lf ++ ((v.alphas ++ al) ++ tail).take lf))) * multilinearEval folded tail = claim

instance (logN i : Nat) (v : WhirState) (al folded : List E) (qs : List Nat) (words : List (List K)) : Decidable (lastRows logN i v al folded qs words) := inferInstanceAs (Decidable (_ = true))
instance (lf : Nat) (B : List E → E) (v : WhirState) (al folded tail : List E) (claim : E) : Decidable (lastValue lf B v al folded tail claim) := inferInstanceAs (Decidable (_ = _))

/-- The verifier's program of the last level. -/
theorem whirLevels_last (logN lf : Nat) (B : List E → E) (i : Nat) (level : Whir.Level) (v : WhirState) :
    whirLevels logN lf B i [level] v = (sumcheck v.claim 3 (List.replicate level.fold none)).bind fun ac ↦
      let mu := logN - (v.alphas ++ ac.1).length
      (VerifierProgram.readScalars (2 ^ mu)).bind fun folded ↦ (VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦
      (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦ (VerifierProgram.queryOpenings i qs).bind fun words ↦
      (VerifierProgram.require (lastRows logN i v ac.1 folded qs words)).bind fun _ ↦ (sumcheck ac.2 3 (List.replicate mu none)).bind fun tc ↦
        VerifierProgram.require (lastValue lf B v ac.1 folded tc.1 tc.2) := rfl

/-- **The last level of an accepted run** ends with `finalAt`'s transcript, or at a search that finds no nonce. -/
theorem last_step {logN lf : Nat} {B : List E → E} {i : Nat} {level : Whir.Level} {v : WhirState} {s : LevelState} {sp : Sponge} (hmu : s.mu = logN - v.alphas.length) (hcs : s.cs.length = i + 1)
    (hp : s.p.size = 2 ^ s.mu) (hfold : level.fold ≤ s.mu) (hh : Holds s.ps.fs sp) (ha : Accepts (whirLevels logN lf B i [level] v) (some (levelsA s.mu [level] s.w s.p)) sp s.cs) :
    let π := keccakF1600
    let P := whirLevels logN lf B i [level] v
    let S := levelsA s.mu [level] s.w s.p
    let q := (s.rounds π level.fold).bind fun s ↦
      (play π ((Script.sendList s.p.toList).bind fun _ ↦ (Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ Script.follow (sampleQueries (s.mu + level.logInvRate) level.queries)) s.ps).map fun q ↦
        (({ s with ps := q.2 } : LevelState), q.1)
    let o := (q.bind fun q ↦ (q.1.opened i q.2).map fun s ↦ (s, q.2)).bind fun q ↦ (play π (foldRoundsA q.1.mu q.1.w q.1.p) q.1.ps).map (·.2)
    (q = none ∧ o = none ∧ Halts π P S s.ps s.cs) ∨ ∃ ps, o = some ps ∧ Moves π P S s.ps s.cs (.ret ()) (.ret ()) ps s.cs := by
  intro π P S q o
  have hq : q = (s.rounds π level.fold).bind fun s ↦
      (play π ((Script.sendList s.p.toList).bind fun _ ↦ (Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ Script.follow (sampleQueries (s.mu + level.logInvRate) level.queries)) s.ps).map fun q ↦
        (({ s with ps := q.2 } : LevelState), q.1) := rfl
  have ho : o = (q.bind fun q ↦ (q.1.opened i q.2).map fun s ↦ (s, q.2)).bind fun q ↦ (play π (foldRoundsA q.1.mu q.1.w q.1.p) q.1.ps).map (·.2) := rfl
  have hacc : Accepts P (some S) sp s.cs := ha
  clear_value q o
  have hP : P = whirLevels logN lf B i [level] v := rfl
  have hS : S = levelsA s.mu [level] s.w s.p := rfl
  clear_value P S
  have hrun : Moves π P S s.ps s.cs (whirLevels logN lf B i [level] v) (levelsA s.mu [level] s.w s.p) s.ps s.cs := by rw [hP, hS]; exact .refl
  rw [whirLevels_last, levelsA_cons, foldRoundsA, Script.bind_assoc] at hrun
  rcases (lock_rounds level.fold v.claim (s.w, s.p)).run (π := π) _ _ s.ps s.cs with ⟨h1, h2⟩ | ⟨ac, ⟨rs, w1, p1⟩, ps1, h1, ⟨hrs, hlen⟩, h2⟩
  · have hq0 : q = none := by rw [hq, LevelState.rounds, h1]; rfl
    exact .inl ⟨hq0, by rw [ho, hq0]; rfl, hrun.halts h2⟩
  have hrun := hrun.trans h2
  have hmu' : logN - (v.alphas ++ ac.1).length = s.mu - level.fold := by
    rw [List.length_append, hrs]; simp only at hlen ⊢; omega
  have hsize : p1.toList.length = 2 ^ (s.mu - level.fold) := by
    have := rounds_size (π := π) level.fold s.mu s.w s.p s.ps hp hfold
    rw [h1] at this
    rw [Array.length_toList]; exact this _ rfl
  simp only [hmu', ← hsize, ProverAsm.Script.ret_bind, afterFolds_last] at hrun
  rw [LevelState.rounds, h1, Option.map_some, Option.bind_some] at hq
  simp only at hq
  set mu := s.mu - level.fold with hmudef
  -- the folded polynomial, the proof of work, the queries
  have L1 : Lock (fun (a : List E × List Nat) (b : List Nat) ↦ a = (p1.toList, b))
      ((VerifierProgram.readScalars p1.toList.length).bind fun folded ↦ (VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦
        (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦ .ret (folded, qs))
      ((Script.sendList p1.toList).bind fun _ ↦ (Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ Script.follow (sampleQueries (mu + level.logInvRate) level.queries)) :=
    (lock_readScalars _).bind fun a _ h ↦ lock_grind.bind fun _ _ _ ↦ by
      subst h
      have := (samples_queries (mu + level.logInvRate) level.queries level.queries).lock.bind (R' := fun (a : List E × List Nat) (b : List Nat) ↦ a = (p1.toList, b))
        (f := fun qs ↦ .ret (p1.toList, qs)) (g := Script.ret) fun a b h ↦ .ret (by rw [h])
      rwa [Script.bind_ret] at this
  rw [show ∀ (f : List E → List Nat → VerifierProgram Unit), ((VerifierProgram.readScalars p1.toList.length).bind fun folded ↦ (VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦
        (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦ f folded qs) =
      ((VerifierProgram.readScalars p1.toList.length).bind fun folded ↦ (VerifierProgram.grindProofOfWork Whir.queryGrindingBits).bind fun _ ↦
        (sampleQueries (mu + level.logInvRate) level.queries).bind fun qs ↦ .ret (folded, qs)).bind fun q ↦ f q.1 q.2 from fun f ↦ by simp only [Script.vbind_assoc]; rfl,
    show ∀ (g : List Nat → Script Unit), ((Script.sendList p1.toList).bind fun _ ↦ (Script.grindBits Whir.queryGrindingBits).bind fun _ ↦
        (Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind g) =
      ((Script.sendList p1.toList).bind fun _ ↦ (Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ Script.follow (sampleQueries (mu + level.logInvRate) level.queries)).bind g from
        fun g ↦ by simp only [Script.bind_assoc]] at hrun
  rcases L1.run (π := π) _ _ ps1 s.cs with ⟨h3, h4⟩ | ⟨_, qs, ps2, h3, rfl, h4⟩
  · have hq0 : q = none := by rw [hq, h3]; rfl
    exact .inl ⟨hq0, by rw [ho, hq0]; rfl, hrun.halts h4⟩
  have hrun := hrun.trans h4
  rw [h3, Option.map_some] at hq
  simp only at hrun
  -- the opening
  have hi : i < s.cs.length := by omega
  have hget : s.cs[i]? = some s.cs[i] := List.getElem?_eq_getElem hi
  have hrun := hrun.trans (run_query _ _ _ _ _ hget)
  -- the rows' check
  obtain ⟨sp', hh', hacc'⟩ := hrun.accepts hh hacc
  have hc1 : ∀ {c : Prop} [Decidable c] {γ : Type} {f : Unit → VerifierProgram γ} {T : Option (Script Unit)} {sq : Sponge} {cs : List (Tree × Nat)},
      Accepts ((VerifierProgram.require c).bind f) T sq cs → c := by
    intro c _ γ f T sq cs h
    by_contra hc
    rw [VerifierProgram.require, ite_eq_right hc] at h
    exact h
  have hreq : ∀ {c : Prop} [Decidable c] {γ : Type} {f : Unit → VerifierProgram γ}, c → (VerifierProgram.require c).bind f = f () := by
    intro c _ γ f hc
    rw [VerifierProgram.require, ite_eq_left hc]; rfl
  rw [hreq (hc1 hacc')] at hrun
  -- the tail
  rw [foldRoundsA, Script.bind_assoc] at hrun
  have hq' : (q.bind fun q ↦ (q.1.opened i q.2).map fun s ↦ (s, q.2)) =
      some (({ mu := mu, w := w1, p := p1, rs := rs, ps := ps2.addMerkleOpening (s.cs[i].1.openingBytes s.cs[i].2 qs), cs := s.cs } : LevelState), qs) := by
    rw [hq, Option.bind_some, LevelState.opened]
    simp only
    rw [hget]; rfl
  rw [hq', Option.bind_some] at ho
  simp only at ho
  rcases (lock_rounds mu ac.2 (w1, p1)).run (π := π) _ _ (ps2.addMerkleOpening (s.cs[i].1.openingBytes s.cs[i].2 qs)) s.cs with ⟨h5, h6⟩ | ⟨tc, r, ps3, h5, -, h6⟩
  · exact absurd h5 (Option.isSome_iff_ne_none.mp (rounds_isSome _ _ _))
  have hrun := hrun.trans h6
  obtain ⟨sp'', -, hacc''⟩ := hrun.accepts hh hacc
  have hlast : VerifierProgram.require (lastValue lf B v ac.1 p1.toList tc.1 tc.2) = .ret () := by
    have := hacc''
    by_contra hne
    rw [VerifierProgram.require] at this hne
    split at hne
    · exact hne rfl
    · rename_i hc
      rw [ite_eq_right hc] at this
      exact this
  rw [hlast] at hrun
  refine .inr ⟨ps3, ?_, hrun⟩
  rw [ho, foldRoundsA]
  have hb : play π ((sumcheckBy prodRound prodFold (List.replicate mu none) (w1, p1)).bind fun r ↦ .ret r.2) (ps2.addMerkleOpening (s.cs[i].1.openingBytes s.cs[i].2 qs)) = some (r.2, ps3) := by
    rw [play_bind, h5]; rfl
  rw [hb]; rfl

section

variable {π : KeccakState → KeccakState} {levels : List Whir.Level} {start : LevelState}

/-- The polynomial of the state at level `l` has the size its number of variables names. -/
theorem levelAt_size (hp : start.p.size = 2 ^ start.mu) (hf : (levels.map (·.fold)).sum ≤ start.mu) : ∀ l s, l < levels.length → levelAt π levels start l = some s →
    s.p.size = 2 ^ s.mu ∧ s.mu = start.mu - ((levels.take l).map (·.fold)).sum
  | 0, s, _, h => by cases h; exact ⟨hp, rfl⟩
  | l + 1, s, hl, h => by
    rw [levelAt] at h
    obtain ⟨s0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := levelAt_size hp hf l s0 (by omega) h0
    have hle : ((levels.take l).map (·.fold)).sum + levels[l].fold ≤ start.mu := by
      have h3 := congrArg (fun L ↦ (L.map (·.fold)).sum) (List.take_append_drop (l + 1) levels)
      simp only [List.map_append, List.sum_append] at h3
      rw [List.take_succ_eq_append_getElem (by omega : l < levels.length)] at h3
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h3
      omega
    rw [List.getElem?_eq_getElem (by omega : l < levels.length), List.getElem?_eq_getElem hl] at h
    dsimp only at h
    obtain ⟨s1, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, h5, rfl⟩ := Option.map_eq_some_iff.mp h3
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h4
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨rounds_size (π := π) _ _ _ _ _ h1 (by omega) r h5, ?_⟩
    show s0.mu - levels[l].fold = _
    rw [List.take_succ_eq_append_getElem (by omega : l < levels.length), h2]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem play_sendList : ∀ (xs : List E) (ps : ProverState), (play π (Script.sendList xs) ps).isSome
  | [], _ => rfl
  | _ :: xs, _ => play_sendList xs _

/-- **The search for a nonce fails in the last level, `l`.** -/
@[expose] def NoNonceLast (π : KeccakState → KeccakState) (levels : List Whir.Level) (start : LevelState) (l : Nat) : Prop :=
  ∃ s, lastSent π levels start l = some s ∧ s.ps.grind π Whir.queryGrindingBits = none

/-- `queriesAt` is `none` exactly when a search failed, in this level or earlier. -/
theorem queriesAt_eq_none (hcs : start.cs.length = 1) {l : Nat} (hl : l + 1 < levels.length) : queriesAt π levels start l = none ↔ ∃ j ≤ l, NoNonceAt π levels start j := by
  rw [← (show (∃ j < l + 1, NoNonceAt π levels start j) ↔ _ from exists_congr fun j ↦ by rw [Nat.lt_succ_iff]), ← levelAt_eq_none hcs (l + 1) hl, levelAt_succ hl, queriesAt]
  cases hc : commitAt π levels start l with
  | none => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | some c =>
    have hlen := commitAt_trees (π := π) hcs hc
    rw [List.getElem?_eq_getElem (by omega : l < levels.length), Option.bind_some, Option.bind_some, Option.bind_some]
    cases c.1.queries π levels[l] with
    | none => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | some q =>
      rw [Option.bind_some, LevelState.glued, List.getElem?_eq_getElem (by omega : l < c.1.cs.length)]
      exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩

/-- The openings add no other `none`. -/
theorem openedAt_eq_none (hcs : start.cs.length = 1) {l : Nat} (hl : l + 1 < levels.length) : openedAt π levels start l = none ↔ ∃ j ≤ l, NoNonceAt π levels start j := by
  rw [← queriesAt_eq_none hcs hl, openedAt]
  cases hq : queriesAt π levels start l with
  | none => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | some q =>
    rw [queriesAt] at hq
    obtain ⟨c, hc, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨_, -, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hq
    have hlen := commitAt_trees (π := π) hcs hc
    rw [Option.bind_some, LevelState.opened, List.getElem?_eq_getElem (by show l < c.1.cs.length; omega)]
    exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩

/-- **The end is `none` exactly when a search failed**, in an earlier level or in the last. -/
theorem finalAt_eq_none (hcs : start.cs.length = 1) {l : Nat} (hl : levels.length = l + 1) :
    (lastQueries π levels start l = none ↔ (∃ j < l, NoNonceAt π levels start j) ∨ NoNonceLast π levels start l) ∧
    (lastOpened π levels start l = none ↔ lastQueries π levels start l = none) ∧ (finalAt π levels start = none ↔ lastQueries π levels start l = none) := by
  have hlt : l < levels.length := by omega
  have hA : lastQueries π levels start l = none ↔ (∃ j < l, NoNonceAt π levels start j) ∨ NoNonceLast π levels start l := by
    rw [← levelAt_eq_none hcs l hlt, NoNonceLast, lastQueries]
    cases hs : lastSent π levels start l with
    | none =>
      refine ⟨fun _ ↦ .inl ?_, fun _ ↦ rfl⟩
      by_contra hne
      obtain ⟨s0, h0⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (rounds_isSome (π := π) levels[l].fold (s0.w, s0.p) s0.ps)
      rw [lastSent, roundsAt, h0, Option.bind_some, List.getElem?_eq_getElem hlt, Option.bind_some, LevelState.rounds, hr, Option.map_some, Option.bind_some] at hs
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (play_sendList (π := π) r.1.2.2.toList r.2)
      simp only [ht] at hs
      cases hs
    | some s =>
      have h0 : levelAt π levels start l ≠ none := by
        intro h
        rw [lastSent, roundsAt, h] at hs; cases hs
      rw [Option.bind_some, List.getElem?_eq_getElem hlt, Option.bind_some, Option.map_eq_none_iff]
      have h1 : play π ((Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ Script.follow (sampleQueries (s.mu + levels[l].logInvRate) levels[l].queries)) s.ps =
          (s.ps.grind π Whir.queryGrindingBits).bind fun ps ↦ play π (Script.follow (sampleQueries (s.mu + levels[l].logInvRate) levels[l].queries)) ps := rfl
      rw [h1]
      constructor
      · intro h
        refine .inr ⟨s, rfl, ?_⟩
        cases hg : s.ps.grind π Whir.queryGrindingBits with
        | none => rfl
        | some ps =>
          rw [hg, Option.bind_some] at h
          have := play_samples (π := π) (samples_queries (s.mu + levels[l].logInvRate) levels[l].queries levels[l].queries) Script.ret (fun _ _ ↦ rfl) ps
          rw [Script.bind_ret] at this
          exact absurd h (Option.isSome_iff_ne_none.mp this)
      · rintro (h | ⟨s', h2, h3⟩)
        · exact absurd h h0
        · cases h2; rw [h3]; rfl
  have hB : lastOpened π levels start l = none ↔ lastQueries π levels start l = none := by
    rw [lastOpened]
    cases hq : lastQueries π levels start l with
    | none => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | some q =>
      rw [lastQueries] at hq
      obtain ⟨s, hs, hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨_, -, hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [lastSent, roundsAt] at hs
      obtain ⟨s1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨s0, h0, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h1
      have hlen := levelAt_trees (π := π) hcs l s0 h0
      rw [Option.bind_some, LevelState.opened, List.getElem?_eq_getElem (by show l < s0.cs.length; omega)]
      exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  refine ⟨hA, hB, ?_⟩
  rw [← hB, finalAt, show levels.length - 1 = l by omega]
  cases lastOpened π levels start l with
  | none => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | some q =>
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (rounds_isSome (π := π) q.1.mu (q.1.w, q.1.p) q.1.ps)
    rw [Option.bind_some, foldRoundsA, play_bind, hr]
    exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩

end

/-- **`finalAt` is the transcript at the end of the specification's run**, for a script the verifier accepts: the run comes to both ends in that state, or it stops at a search that finds no
nonce and `finalAt` is `none`. -/
theorem finalAt_moves {logN lf : Nat} {B : List E → E} {levels : List Whir.Level} {v : WhirState} {start : LevelState} {sp : Sponge} (hmu : start.mu = logN - v.alphas.length)
    (hcs : start.cs.length = 1) (hp : start.p.size = 2 ^ start.mu) (hf : (levels.map (·.fold)).sum ≤ start.mu) (hne : levels ≠ []) (hh : Holds start.ps.fs sp)
    (ha : Accepts (whirLevels logN lf B 0 levels v) (some (levelsA start.mu levels start.w start.p)) sp start.cs) :
    let P := whirLevels logN lf B 0 levels v
    let S := levelsA start.mu levels start.w start.p
    match finalAt keccakF1600 levels start with
    | none => Halts keccakF1600 P S start.ps start.cs
    | some ps => ∃ cs, Moves keccakF1600 P S start.ps start.cs (.ret ()) (.ret ()) ps cs := by
  intro P S
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ hne (List.length_eq_zero_iff.mp h))
  have hlt : l < levels.length := by omega
  have hm := levelAt_moves (π := keccakF1600) (lf := lf) (B := B) (levels := levels) hmu hcs l hlt
  have hL : levels.length - 1 = l := by omega
  cases h : levelAt keccakF1600 levels start l with
  | none =>
    have : finalAt keccakF1600 levels start = none := by rw [finalAt, hL, lastOpened, lastQueries, lastSent, roundsAt, h]; rfl
    rw [this]
    rw [h] at hm
    exact hm
  | some s =>
    rw [h] at hm
    obtain ⟨v', h1, h2, h3⟩ := hm
    obtain ⟨h4, h5⟩ := levelAt_size hp hf l s hlt h
    have hd : levels.drop l = [levels[l]] := by rw [List.drop_eq_getElem_cons hlt, List.drop_eq_nil_of_le (by omega)]
    have hle : levels[l].fold ≤ s.mu := by
      have h6 := congrArg (fun L ↦ (L.map (·.fold)).sum) (List.take_append_drop l levels)
      simp only [List.map_append, List.sum_append, hd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h6
      omega
    rw [hd] at h3
    obtain ⟨sp', hh', ha'⟩ := h3.accepts hh ha
    have hfin : finalAt keccakF1600 levels start = (((s.rounds keccakF1600 levels[l].fold).bind fun s ↦
        (play keccakF1600 ((Script.sendList s.p.toList).bind fun _ ↦ (Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ Script.follow (sampleQueries (s.mu + levels[l].logInvRate) levels[l].queries)) s.ps).map fun q ↦
          (({ s with ps := q.2 } : LevelState), q.1)).bind fun q ↦ (q.1.opened l q.2).map fun s ↦ (s, q.2)).bind fun q ↦ (play keccakF1600 (foldRoundsA q.1.mu q.1.w q.1.p) q.1.ps).map (·.2) := by
      rw [finalAt, hL, lastOpened, lastQueries, lastSent, roundsAt, h, Option.bind_some, List.getElem?_eq_getElem hlt, Option.bind_some]
      cases s.rounds keccakF1600 levels[l].fold with
      | none => rfl
      | some s1 =>
        simp only [Option.bind_some]
        rw [play_bind]
        cases play keccakF1600 (Script.sendList s1.p.toList) s1.ps <;> rfl
    rw [hfin]
    rcases last_step h1 h2 h4 hle hh' ha' with ⟨-, h6, h7⟩ | ⟨ps, h6, h7⟩
    · rw [h6]; exact h3.halts h7
    · rw [h6]; exact ⟨_, h3.trans h7⟩

end

#guard_axioms levelAt_spec
#guard_axioms queriesAt_eq_none
#guard_axioms openedAt_eq_none
#guard_axioms finalAt_eq_none
#guard_axioms finalAt_moves
#guard_axioms levelAt_eq_none
#guard_axioms commitAt_eq_none

end

end ProverAsm.Model.Whir.Recursive
