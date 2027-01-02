module

public import ProverAsm.Model.Whir.Recursive.LevelAt
public import ProverAsm.Model.Whir.Recursive.Queries
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Whir.Rec.Grind.Ground
import ProverAsm.Heavy

/-!
# The level's proof of work and queries, on the sponge

The callees' contracts speak of the verifier's sponge; the cuts of the recursive prover speak of the prover's state (`queriesAt`, `lastQueries`). `Holds` relates the two.

- `play_drive`: a script that sends and samples moves both alike.
- `grind_none`, `grind_some`: `grind` fails on both or sends the same nonce.
- `sampled_after`: after the query sampler no challenge of a `grind` waits.
- `queriesAt_of`, `lastQueries_of`: the cut's state from the callees' results.
-/

namespace ProverAsm.Whir.Rec.Grind

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Transcript ProverAsm.Model.Whir.Recursive
open ProverAsm.Contract.Whir (driveSS)
open ProverAsm.Statement.Transcript (sampled observed)
open ProverAsm.Statement.TranscriptTier (grindFound)

public section

/-- **A script that sends and samples** moves the prover's state as the sponge. -/
theorem play_drive {α : Type} : ∀ (S : Script α) {ps : ProverState} {sp : Sponge} {r : α × Sponge × List UInt8}, Holds ps.fs sp → driveSS S sp ps.proof = some r →
    ∃ ps', play keccakF1600 S ps = some (r.1, ps') ∧ Holds ps'.fs r.2.1 ∧ ps'.proof = r.2.2 ∧ ps'.openings = ps.openings
  | .ret a, ps, sp, r, h, hr => by
    cases hr
    exact ⟨ps, rfl, h, rfl, rfl⟩
  | .send x S, ps, sp, r, h, hr => by
    have h1 : Holds (ps.addScalar keccakF1600 x).fs (observed sp x) := by rw [addScalar_fs]; exact holds_observe _ h x
    obtain ⟨ps', h2, h3, h4, h5⟩ := play_drive S h1 (by rw [addScalar_proof]; exact hr)
    exact ⟨ps', h2, h3, h4, h5.trans (addScalar_openings ..)⟩
  | .sample S, ps, sp, r, h, hr => by
    have h0 := holds_sample keccakF1600 h
    have e : (ps.sample keccakF1600).1 = (sampled sp).1 := by rw [sample_fst]; exact h0.1
    have h1 : Holds (ps.sample keccakF1600).2.fs (sampled sp).2 := by rw [sample_fs]; exact h0.2
    obtain ⟨ps', h2, h3, h4, h5⟩ := play_drive (S (sampled sp).1) h1 (by rw [sample_proof]; exact hr)
    refine ⟨ps', ?_, h3, h4, h5.trans (sample_openings ..)⟩
    show play keccakF1600 (S (ps.sample keccakF1600).1) (ps.sample keccakF1600).2 = _
    rw [e]
    exact h2
  | .grind _, _, _, _, _, hr => nomatch hr
  | .commit _ _, _, _, _, _, hr => nomatch hr
  | .query _, _, _, _, _, hr => nomatch hr

/-- `grind` fails on the state where the search fails on the sponge. -/
theorem grind_none {ps : ProverState} {sp : Sponge} (h : Holds ps.fs sp) (hg : grindFound sp = none) : ps.grind keccakF1600 Whir.queryGrindingBits = none := by
  have h1 := holds_grind keccakF1600 h (bits := Whir.queryGrindingBits) (by decide) (by decide)
  rw [show Id.run (findNonceM (m := Id) keccakF1600 Whir.queryGrindingBits sp) = none from hg] at h1
  cases h2 : ps.fs.grind keccakF1600 Whir.queryGrindingBits with
  | none => rw [ProverState.grind, h2]
  | some r =>
    rw [h2] at h1
    obtain ⟨_ | _, _⟩ := r <;> exact h1.elim

/-- Where the search finds `x`, `grind` binds it and sends its bytes. -/
theorem grind_some {ps : ProverState} {sp : Sponge} {x : E} (h : Holds ps.fs sp) (hg : grindFound sp = some x) :
    ∃ ps', ps.grind keccakF1600 Whir.queryGrindingBits = some ps' ∧ Holds ps'.fs (Id.run (absorbNonce (m := Id) keccakF1600 sp x)).2 ∧
      ps'.proof = ps.proof ++ x.toBytes ∧ ps'.openings = ps.openings := by
  have h1 := holds_grind keccakF1600 h (bits := Whir.queryGrindingBits) (by decide) (by decide)
  rw [show Id.run (findNonceM (m := Id) keccakF1600 Whir.queryGrindingBits sp) = some x from hg] at h1
  cases h2 : ps.fs.grind keccakF1600 Whir.queryGrindingBits with
  | none => rw [h2] at h1; exact h1.elim
  | some r =>
    rw [h2] at h1
    obtain ⟨_ | n, fs⟩ := r
    · exact h1.elim
    · obtain ⟨rfl, h3⟩ := h1
      exact ⟨ProverState.send { ps with fs := fs } (nonceOf n), by rw [ProverState.grind, h2]; rfl, h3, rfl, rfl⟩

/-- After a draw nothing grounds. -/
theorem sampled_ground (s : Sponge) : (sampled s).2.ground = none := by
  obtain ⟨st, pd, gr⟩ := s
  cases gr <;> rfl

/-- The sampler's loop keeps a sponge where nothing grounds. -/
theorem loop_ground {b d per n : Nat} : ∀ {f : Nat} {out : List Nat} {sp : Sponge} {pf : List UInt8} {r : List Nat × Sponge × List UInt8}, sp.ground = none →
    driveSS (sampleLoop b d per n f out) sp pf = some r → r.2.1.ground = none
  | 0, out, sp, pf, r, h, hr => by cases hr; exact h
  | f + 1, out, sp, pf, r, h, hr => by
    unfold sampleLoop at hr
    split at hr
    · exact loop_ground (sampled_ground sp) hr
    · cases hr; exact h

/-- **After the query sampler nothing grounds**: its first draw takes what `grind` left. -/
theorem sampled_after {b n : Nat} {sp : Sponge} {pf : List UInt8} {r : List Nat × Sponge × List UInt8} (hn : 0 < n) (hr : driveSS (sampleQueriesOrdered b n) sp pf = some r) :
    r.2.1.ground = none := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold sampleQueriesOrdered sampleLoop at hr
  rw [ite_eq_left (by simp)] at hr
  exact loop_ground (sampled_ground sp) hr

end

public section

variable {levels : List Whir.Level} {start s : LevelState} {l : Nat} {level : Whir.Level} {z : List E}

/-- **No nonce at a level that is not the last.** -/
theorem queriesAt_none (hl : levels[l]? = some level) (hc : commitAt keccakF1600 levels start l = some (s, z)) {sp : Sponge} (h : Holds s.ps.fs sp) (hg : grindFound sp = none) :
    queriesAt keccakF1600 levels start l = none := by
  rw [queriesAt, hc, Option.bind_some, hl, Option.bind_some, LevelState.queries, play_bind]
  rw [show play keccakF1600 (Script.grindBits Whir.queryGrindingBits) s.ps = none from by
    show (s.ps.grind keccakF1600 Whir.queryGrindingBits).bind _ = none
    rw [grind_none h hg]; rfl]
  rfl

/-- **The queries and `λ` of a level that is not the last**, from the sponge's: after the nonce `x`, the queries `qs` that leave the sponge `sp1`, then `λ`. -/
theorem queriesAt_of (hl : levels[l]? = some level) (hc : commitAt keccakF1600 levels start l = some (s, z)) {sp sp1 : Sponge} {x : E} {qs : List Nat} {pf : List UInt8} (h : Holds s.ps.fs sp)
    (hg : grindFound sp = some x) (hd : s.mu + level.logInvRate ≤ 64)
    (hq : driveSS (sampleQueriesOrdered (2 ^ (s.mu + level.logInvRate)) level.queries) (Id.run (absorbNonce (m := Id) keccakF1600 sp x)).2 (s.ps.proof ++ x.toBytes) = some (qs, sp1, pf)) :
    ∃ ps, queriesAt keccakF1600 levels start l = some ({ s with ps := ps }, z, qs, (sampled sp1).1) ∧ Holds ps.fs (sampled sp1).2 ∧ ps.proof = pf ∧ ps.openings = s.ps.openings := by
  obtain ⟨ps1, h1, h2, h3, h4⟩ := grind_some h hg
  rw [← h3] at hq
  obtain ⟨ps2, h5, h6, h7, h8⟩ := play_drive _ h2 hq
  have h9 := holds_sample keccakF1600 h6
  refine ⟨(ps2.sample keccakF1600).2, ?_, ?_, (sample_proof ..).trans h7, (sample_openings ..).trans (h8.trans h4)⟩
  · rw [queriesAt, hc, Option.bind_some, hl, Option.bind_some, LevelState.queries, play_bind, show play keccakF1600 (Script.grindBits Whir.queryGrindingBits) s.ps = some ((), ps1) from by
      show (s.ps.grind keccakF1600 Whir.queryGrindingBits).bind _ = _
      rw [h1]; rfl, Option.bind_some, play_bind, ← sampleQueriesOrdered_eq _ _ hd, h5, Option.bind_some]
    show some _ = _
    rw [show (ps2.sample keccakF1600).1 = (sampled sp1).1 from (sample_fst ..).trans h9.1]
  · rw [sample_fs]; exact h9.2

/-- **No nonce at the last level.** -/
theorem lastQueries_none (hl : levels[l]? = some level) (hc : lastSent keccakF1600 levels start l = some s) {sp : Sponge} (h : Holds s.ps.fs sp) (hg : grindFound sp = none) :
    lastQueries keccakF1600 levels start l = none := by
  rw [lastQueries, hc, Option.bind_some, hl, Option.bind_some, play_bind]
  rw [show play keccakF1600 (Script.grindBits Whir.queryGrindingBits) s.ps = none from by
    show (s.ps.grind keccakF1600 Whir.queryGrindingBits).bind _ = none
    rw [grind_none h hg]; rfl]
  rfl

/-- **The queries of the last level**, from the sponge's. -/
theorem lastQueries_of (hl : levels[l]? = some level) (hc : lastSent keccakF1600 levels start l = some s) {sp sp1 : Sponge} {x : E} {qs : List Nat} {pf : List UInt8} (h : Holds s.ps.fs sp)
    (hg : grindFound sp = some x) (hd : s.mu + level.logInvRate ≤ 64)
    (hq : driveSS (sampleQueriesOrdered (2 ^ (s.mu + level.logInvRate)) level.queries) (Id.run (absorbNonce (m := Id) keccakF1600 sp x)).2 (s.ps.proof ++ x.toBytes) = some (qs, sp1, pf)) :
    ∃ ps, lastQueries keccakF1600 levels start l = some ({ s with ps := ps }, qs) ∧ Holds ps.fs sp1 ∧ ps.proof = pf ∧ ps.openings = s.ps.openings := by
  obtain ⟨ps1, h1, h2, h3, h4⟩ := grind_some h hg
  rw [← h3] at hq
  obtain ⟨ps2, h5, h6, h7, h8⟩ := play_drive _ h2 hq
  refine ⟨ps2, ?_, h6, h7, h8.trans h4⟩
  rw [lastQueries, hc, Option.bind_some, hl, Option.bind_some, play_bind, show play keccakF1600 (Script.grindBits Whir.queryGrindingBits) s.ps = some ((), ps1) from by
      show (s.ps.grind keccakF1600 Whir.queryGrindingBits).bind _ = _
      rw [h1]; rfl, Option.bind_some, ← sampleQueriesOrdered_eq _ _ hd, h5]
  rfl

end

#guard_axioms queriesAt_of
#guard_axioms queriesAt_none
#guard_axioms lastQueries_of
#guard_axioms lastQueries_none
#guard_axioms sampled_after

end ProverAsm.Whir.Rec.Grind
