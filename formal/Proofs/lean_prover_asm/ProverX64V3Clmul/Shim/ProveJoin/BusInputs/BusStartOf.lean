import ProverX64V3Clmul.Shim.ProveJoin.Rows.Values
import ProverAsm.Contract.Prove.TranscriptSizes
import ProverAsm.Transcript.X64Tier.AddScalars
import ProverAsm.Commit.X64.Ood.Entry.Data
import ProverAsm.Heavy

/-!
# The specification's state after the commitment, in the words of the code's contracts

**`opened_of`**: for a stack `q` that cuts the witness's stack, the specification's prover comes to the bus with the sponge and the proof that the code has after the sizes, the root of `q`'s tree and the out-of-domain value.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Transcript (observed seeded sampled)
open ProverAsm.Model.Transcript (ProverState Holds holds_observe holds_sample)
open ProverAsm.Model.Transcript.ProverState
open ProverAsm.Model.Bus.Stages ProverAsm.Model.OrchA
open ProverAsm.Model.Whir.Recursive (play)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

/-! ## No step of the transcript before the bus grinds -/

theorem duplex_ground (π : KeccakState → KeccakState) (fs : ProverAsm.Model.Transcript.FsState) : (fs.duplex π).2.ground = fs.ground := by
  unfold ProverAsm.Model.Transcript.FsState.duplex
  generalize π fs.state = s
  rfl

theorem sample_ground {π : KeccakState → KeccakState} {ps : ProverState} (h : ps.fs.ground = none) : (ps.sample π).2.fs.ground = none ∧ (ps.sample π).2.proof = ps.proof := by
  constructor
  · rw [ProverAsm.Model.Transcript.sample_fs, ProverAsm.Model.Transcript.FsState.sample, h]
    exact (duplex_ground π _).trans h
  · unfold ProverState.sample
    generalize ps.fs.sample π = r
    rfl

theorem absorb_ground (π : KeccakState → KeccakState) (fs : ProverAsm.Model.Transcript.FsState) (x : E) (t : UInt64) : (fs.absorb π x t).ground = fs.ground := by
  have h : (if fs.nPending = rateScalars then (fs.duplex π).2 else fs).ground = fs.ground := by
    split
    · exact duplex_ground π fs
    · rfl
  unfold ProverAsm.Model.Transcript.FsState.absorb
  exact h

theorem observe_ground {π : KeccakState → KeccakState} {fs : ProverAsm.Model.Transcript.FsState} {x : E} (h : fs.ground = none) : (fs.observe π x).ground = none :=
  (absorb_ground π fs x _).trans h

theorem scalar_proof (π : KeccakState → KeccakState) (ps : ProverState) (x : E) : (ps.addScalar π x).proof = ps.proof ++ x.toBytes ∧ (ps.addScalar π x).fs = ps.fs.observe π x := by
  unfold ProverState.addScalar ProverState.send
  generalize ps.fs.observe π x = f
  exact ⟨rfl, rfl⟩

theorem length_E (x : E) : x.toBytes.length = 24 := rfl

theorem scalars_run {π : KeccakState → KeccakState} : ∀ (xs : List E) (ps : ProverState), ps.fs.ground = none → (ps.addScalars π xs).fs.ground = none ∧ (ps.addScalars π xs).proof.length = ps.proof.length + 24 * xs.length
  | [], _, h => ⟨h, rfl⟩
  | x :: xs, ps, h => by
    obtain ⟨e1, e2⟩ := scalar_proof π ps x
    obtain ⟨h1, h2⟩ := scalars_run xs (ps.addScalar π x) (by rw [e2]; exact observe_ground h)
    have e : ps.addScalars π (x :: xs) = (ps.addScalar π x).addScalars π xs := by unfold ProverState.addScalars; rw [List.foldl_cons]
    rw [e]
    refine ⟨h1, h2.trans ?_⟩
    rw [e1, List.length_append, length_E, List.length_cons]
    omega

/-! ## The commitment in the transcript -/

/-- Two stacks that the same words cut have the same codewords. -/
theorem word_of_cut {q stack : Array K} {μ ρ : Nat} (h : StackCut q stack μ) (hN : μ - 6 + ρ ≤ 63) : stackWordFast μ ρ q = stackWordFast μ ρ stack := by
  have h0 : StackCut q q μ := let ⟨n, h1, h2, _⟩ := h; ⟨n, h1, h2, fun _ ↦ rfl⟩
  exact (whirCommitA_eq ρ h0 hN).symm.trans (whirCommitA_eq ρ h hN)

theorem padded_of_cut {q stack : Array K} {μ : Nat} (h : StackCut q stack μ) (hs : stack.size = 2 ^ μ) : (Array.ofFn (n := 2 ^ μ) fun i ↦ q.toList.getD i.val 0) = stack := by
  obtain ⟨-, -, -, hg⟩ := h
  refine Array.ext (by rw [Array.size_ofFn, hs]) fun i h1 h2 ↦ ?_
  have := hg i
  rw [Array.getElem_ofFn]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some] at this
  rw [this, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- **The point's draws and the value sent**, from a state that holds the sponge `sp`. -/
theorem play_sample (v : List E → E) : ∀ (n : Nat) (k : List E → List E) (ps : ProverState) (sp : Sponge), ps.fs.ground = none → Holds ps.fs sp →
    ∃ ps', play keccakF1600 ((Script.sampleN n).bind fun z ↦ (Script.sendE (v (k z))).bind fun _ ↦ .ret (k z, v (k z))) ps = some ((k (sampledN sp n).1, v (k (sampledN sp n).1)), ps') ∧
      Holds ps'.fs (observed (sampledN sp n).2 (v (k (sampledN sp n).1))) ∧ ps'.proof = ps.proof ++ (v (k (sampledN sp n).1)).toBytes ∧ ps'.fs.ground = none := by
  intro n
  induction n with
  | zero =>
    intro k ps sp hg h
    refine ⟨ps.addScalar keccakF1600 (v (k [])), rfl, ?_, ProverAsm.Model.Transcript.addScalar_proof .., by rw [(scalar_proof _ _ _).2]; exact observe_ground hg⟩
    rw [ProverAsm.Model.Transcript.addScalar_fs]
    exact holds_observe keccakF1600 h _
  | succ n ih =>
    intro k ps sp hg h
    have hs := holds_sample keccakF1600 h
    have e1 : (ps.sample keccakF1600).1 = (sampled sp).1 := (ProverAsm.Model.Transcript.sample_fst keccakF1600 ps).trans hs.1
    obtain ⟨ps', h1, h2, h3, h4⟩ := ih (fun z ↦ k ((sampled sp).1 :: z)) (ps.sample keccakF1600).2 (sampled sp).2 (sample_ground hg).1 (by
      rw [ProverAsm.Model.Transcript.sample_fs]
      exact hs.2)
    refine ⟨ps', ?_, h2, by rw [h3, ProverAsm.Model.Transcript.sample_proof]; rfl, h4⟩
    rw [Script.sampleN_succ_bind]
    show play keccakF1600 _ (ps.sample keccakF1600).2 = _
    rw [e1]
    exact h1

/-- **The specification's prover at the bus**, for the stack `q` of the code: the out-of-domain point and value are what the sponge after the sizes and the root gives, and the state holds the sponge and the proof that the code has. -/
theorem opened_of {W : Witness} {q : Array K} {ρ : Nat} {iv pi : Digest256} {xs : List (BitVec 64)} (hq : StackCut q W.stack W.layout.stackLog) (hs : W.stack.size = 2 ^ W.layout.stackLog) (hN : W.layout.stackLog - 6 + ρ ≤ 63)
    (hx : xs.map ProverAsm.Contract.Transcript.sizeE = W.announce ρ) :
    let root := treeRoot (W.layout.stackLog - 6 + ρ) (committedWord W.layout.stackLog ρ q.toList)
    let sp := sampledN (rootObserved (ProverAsm.Contract.Transcript.announced (seeded iv pi) xs) root) W.layout.stackLog
    let v := mleK (Array.ofFn (n := 2 ^ W.layout.stackLog) fun i ↦ q.toList.getD i.val 0) sp.1
    ∃ ps, opened keccakF1600 W ρ (W.layout.stackLog - 6 + ρ) (.new keccakF1600 iv pi) = some ((sp.1, v), ps) ∧ Holds ps.fs (observed sp.2 v) ∧
      ps.proof = (ProverAsm.Contract.Transcript.announcedBytes xs ++ digestBytes root) ++ v.toBytes ∧ (observed sp.2 v).ground = none := by
  intro root sp v
  obtain ⟨h1, h2, -⟩ := ProverAsm.Transcript.X64Tier.AddScalars.addScalars_holds (.new keccakF1600 iv pi) (ProverAsm.Model.Transcript.holds_new keccakF1600 iv pi) (W.announce ρ)
  have hroot : (stackTreeOf keccakF1600 W ρ (W.layout.stackLog - 6 + ρ)).root = root := by
    show _ = (Id.run (buildTreeM (m := Id) keccakF1600 _ (stackWordFast _ _ q.toList.toArray))).root
    rw [Array.toArray_toList, word_of_cut hq hN]
    rfl
  have h3 : Holds ((ProverState.addScalars keccakF1600 (.new keccakF1600 iv pi) (W.announce ρ)).addRoot keccakF1600 root).fs (rootObserved (ProverAsm.Contract.Transcript.announced (seeded iv pi) xs) root) := by
    rw [ProverAsm.Model.Transcript.addRoot_fs, ProverAsm.Contract.Transcript.announced_eq, hx]
    exact holds_observe keccakF1600 (holds_observe keccakF1600 h1 _) _
  have g1 := (scalars_run (π := keccakF1600) (W.announce ρ) (.new keccakF1600 iv pi) rfl).1
  obtain ⟨ps, h4, h5, h6, h7⟩ := play_sample (mleK W.stack) W.layout.stackLog id _ _ (by rw [ProverAsm.Model.Transcript.addRoot_fs]; exact observe_ground (observe_ground g1)) h3
  have hv : v = mleK W.stack sp.1 := by show mleK (Array.ofFn _) _ = _; rw [padded_of_cut hq hs]
  refine ⟨ps, ?_, hv ▸ h5, ?_, hv ▸ h5.ground.symm.trans h7⟩
  · unfold opened
    rw [hroot, hv]
    exact h4
  · rw [h6, ProverAsm.Model.Transcript.addRoot_proof, h2, ProverAsm.Contract.Transcript.announcedBytes_eq, hx, hv]
    rfl

#guard_axioms opened_of

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
