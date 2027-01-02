module

public import ProverAsm.Contract.Whir.RecCut
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
import ProverAsm.Model.Merkle.Builder
import ProverAsm.Model.Whir.Recursive.Commit
import ProverAsm.Heavy

/-!
# The transcript of a level's next commitment

- `play_sampleN`: the model's draws are the sponge's.
- `cutNodes_last`: the last node that a cut tree keeps is its root.
- `commit_play`: the model's `commit`, on the sponge.
-/

namespace ProverAsm.Whir.Rec.Commit

open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Whir
open ProverAsm.Statement.TranscriptTier (rootObserved)
open ProverAsm.Model.Transcript (Holds ProverState)
open ProverAsm.Model.Whir.Recursive (LevelState play ligeroCommitExt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

public section

theorem play_sampleN : ∀ (n : Nat) (ps : ProverState) (sp : Sponge), Holds ps.fs sp → ∃ fs, Holds fs (sampledN sp n).2 ∧ play keccakF1600 (Script.sampleN n) ps = some ((sampledN sp n).1, { ps with fs := fs })
  | 0, ps, _, h => ⟨ps.fs, h, rfl⟩
  | n + 1, ps, sp, h => by
    obtain ⟨h1, h2⟩ := ProverAsm.Model.Transcript.holds_sample keccakF1600 h
    have e1 : (ps.sample keccakF1600).1 = (sampled sp).1 := (ProverAsm.Model.Transcript.sample_fst _ _).trans h1
    have e2 : (ps.sample keccakF1600).2 = { ps with fs := (ps.fs.sample keccakF1600).2 } := rfl
    obtain ⟨fs, h3, h4⟩ := play_sampleN n (ps.sample keccakF1600).2 (sampled sp).2 h2
    refine ⟨fs, h3, ?_⟩
    have e : Script.sampleN (n + 1) = .sample fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs) := rfl
    rw [e, play, ProverAsm.Model.Whir.Recursive.play_bind, h4, e1]
    rfl

/-- **The root is the last node.** -/
theorem cutNodes_last (N : Nat) (word : Word) (h0 : cutNodes N (cutOf N) word ≠ []) : (cutNodes N (cutOf N) word).getLast h0 = treeRoot N word := by
  have hc : cutOf N ≤ N := by
    unfold cutOf
    split <;> omega
  have e : cutNodes N (cutOf N) word = ((List.range (N - cutOf N)).flatMap fun l ↦ (List.range (2 ^ (N - (cutOf N + l)))).map fun i ↦ treeNode N word (cutOf N + l) i) ++ [treeRoot N word] := by
    unfold cutNodes
    rw [show N + 1 - cutOf N = N - cutOf N + 1 by omega, List.range_succ, List.flatMap_append, List.flatMap_singleton, show cutOf N + (N - cutOf N) = N by omega, Nat.sub_self]
    rfl
  simp only [e, List.getLast_append, List.getLast_singleton]
  simp

/-- **The level's commitment on the sponge**: the root is added, `z` is drawn, the value at `z` is sent. -/
theorem commit_play {s : LevelState} {next : Whir.Level} {sp : Sponge} (h : Holds s.ps.fs sp) {root : Digest256} (hroot : root = treeRoot (s.mu - next.fold + next.logInvRate) (ligeroCommitExt s.p (s.mu - next.fold) next.fold next.logInvRate)) :
    let z := (sampledN (rootObserved sp root) s.mu).1
    ∃ s', s.commit keccakF1600 next = some (s', z) ∧ s'.mu = s.mu ∧ s'.p = s.p ∧ s'.w = s.w ∧ s'.rs = s.rs ∧ Holds s'.ps.fs (observed (sampledN (rootObserved sp root) s.mu).2 (oodSent s z)) ∧
      s'.ps.proof = s.ps.proof ++ KeccakHash.digestBytes root ++ (oodSent s z).toBytes ∧ s'.ps.openings = s.ps.openings := by
  intro z
  have hr : (s.tree keccakF1600 next).root = root := by
    rw [hroot, ProverAsm.Model.Whir.Recursive.ligeroCommitExt_eq]
    rfl
  have h1 : Holds (s.ps.addRoot keccakF1600 root).fs (rootObserved sp root) := ProverAsm.Model.Transcript.holds_observe keccakF1600 (ProverAsm.Model.Transcript.holds_observe keccakF1600 h _) _
  obtain ⟨fs, h2, h3⟩ := play_sampleN s.mu _ _ h1
  generalize hp0 : s.ps.addRoot keccakF1600 root = p0 at h1 h3
  have e1 : p0.proof = s.ps.proof ++ KeccakHash.digestBytes root := hp0 ▸ ProverAsm.Model.Transcript.addRoot_proof keccakF1600 _ _
  have e2 : p0.openings = s.ps.openings := hp0 ▸ ProverAsm.Model.Transcript.addRoot_openings keccakF1600 _ _
  generalize hp1 : ({ p0 with fs := fs } : ProverState) = p1 at h3
  have e3 : p1.fs = fs := hp1 ▸ rfl
  have e4 : p1.proof = p0.proof := hp1 ▸ rfl
  have e5 : p1.openings = p0.openings := hp1 ▸ rfl
  refine ⟨{ s with ps := p1.addScalar keccakF1600 (oodSent s z), cs := s.cs ++ [(s.tree keccakF1600 next, 3 * 2 ^ next.fold)] }, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold LevelState.commit
    rw [hr, hp0, ProverAsm.Model.Whir.Recursive.play_bind, h3]
    simp only [Option.bind_some, Script.sendE, Script.bind, play, Option.map_some]
    rfl
  · show Holds (p1.addScalar keccakF1600 (oodSent s z)).fs _
    rw [ProverAsm.Model.Transcript.addScalar_fs, e3]
    exact ProverAsm.Model.Transcript.holds_observe keccakF1600 h2 _
  · show (p1.addScalar keccakF1600 (oodSent s z)).proof = _
    rw [ProverAsm.Model.Transcript.addScalar_proof, e4, e1]
  · show (p1.addScalar keccakF1600 (oodSent s z)).openings = _
    rw [ProverAsm.Model.Transcript.addScalar_openings, e5, e2]

end

#guard_axioms play_sampleN
#guard_axioms cutNodes_last
#guard_axioms commit_play

end ProverAsm.Whir.Rec.Commit
