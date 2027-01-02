module

public import ProverX64V3Clmul.KeccakGkr.Prove.CallAt
public import ProverX64V3Clmul.KeccakGkr.Prove.Copies
public import ProverX64V3Clmul.KeccakGkr.Prove.Claim
public import ProverAsm.Model.KeccakGkr.Stage.LayerAt
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Sent
import ProverX64V3Clmul.KeccakGkr.StepSums.Job
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Heavy

/-!
# What the layers run so far leave of the claim and of the transcript

`Layered.shape`: for the deployed layer on the witness of a committed column, each claim on the way has a point of `packLog steps + 1`, 1600 weights and 16
instance weights; no challenge of a grind waits in the sponge; and a layer adds at most `24 (4 v + 105)` bytes to the proof, `v` the length of the point.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open ProverAsm.Model.KeccakGkr.Stage (stageLayer stageWitness packLog layerProve_shape stageLayer_spec layerAt_spec layerAt layerRest layerSent packRounds)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (drive_ground drive_sendList packRound_len)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr

public section

/-- A sumcheck whose rounds have at most `n` coefficients sends at most `n + 1` scalars in each. -/
theorem sumcheck_sent {σ : Type} (round : σ → List E) (fold : σ → E → σ) {n : Nat} (hr : ∀ st, (round st).length ≤ n) : ∀ (ms : List (Option E)) (st : σ) {sp sp' : Sponge} {pf pf' : List UInt8} {x : List E × σ},
    drive (sumcheckBy round fold ms st) sp pf = some (x, sp', pf') → pf'.length ≤ pf.length + 24 * ((n + 1) * ms.length)
  | [], _, _, _, _, _, _, h => by cases h; simp
  | m :: ms, st, sp, sp', pf, pf', x, h => by
    simp only [sumcheckBy, drive_bind] at h
    obtain ⟨⟨_, sp1, pf1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨c, sp2, pf2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨y, sp3, pf3⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
    have a1 := drive_sendList _ h1
    have a3 := sumcheck_sent round fold hr ms _ hy
    have a4 : (wire m (round st)).length ≤ n + 1 := by
      have := hr st
      cases m <;> simp only [wire, List.length_drop, List.length_cons] <;> omega
    have e2 : pf1 = pf2 := by cases h2; rfl
    have e3 : pf3 = pf' := by cases h; rfl
    dsimp only at a3
    subst e2 e3
    rw [List.length_cons, Nat.mul_succ]
    omega

/-- **What a layer adds to the proof.** -/
theorem layer_sent {col : Nat → K} {P d : Nat} {claim : KeccakClaim} {sp sp' : Sponge} {pf pf' : List UInt8} {c : KeccakClaim} (h : drive (layerProve col P d claim) sp pf = some (c, sp', pf')) :
    pf'.length ≤ pf.length + 24 * (4 * claim.point.length + 5 * keccakLocalBits + 50) := by
  rw [layerAt_spec 0, drive_bind] at h
  obtain ⟨⟨x, sp1, pf1⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [layerAt, drive_bind, List.take_zero] at hx
  obtain ⟨⟨_, sp2, pf2⟩, h1, hx⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨⟨t, sp3, pf3⟩, h2, hx⟩ := Option.bind_eq_some_iff.1 hx
  have a1 := drive_sendList _ h1
  rw [ProverAsm.Model.KeccakGkr.Stage.length_gCoeffs] at a1
  have e1 : pf1 = pf2 := by cases h2; cases hx; rfl
  simp only [layerRest, drive_bind, List.drop_zero] at h
  obtain ⟨⟨y, sp4, pf4⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨z, sp5, pf5⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨_, sp6, pf6⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b, sp7, pf7⟩, h6, h⟩ := Option.bind_eq_some_iff.1 h
  have a3 := sumcheck_sent _ _ (n := 3) packRound_len _ _ h3
  have a4 := sumcheck_sent _ _ (n := 4) (fun st ↦ (ProverAsm.Model.KeccakGkr.Stage.length_posRound _ st).le) _ _ h4
  have a5 := drive_sendList _ h5
  have e2 : pf' = pf6 := by cases h6; cases h; rfl
  have hb : productBits = 47 := rfl
  simp only [List.length_map, List.length_replicate, List.length_cons, List.length_nil] at a3 a4 a5
  subst e1 e2
  rw [hb] at a1
  omega

variable [Kraken.Labels] {c : Call} {steps : Nat} {col : Array K} {fresh : ProverAsm.Model.KeccakGkr.Witness.Buf} {inputs : Array LeanVM.Semantics.KeccakState}

/-- **The claim and the transcript after `i` layers** of the deployed layer. -/
theorem Layered.shape (hw : c.w = stageWitness steps col fresh) (hs : inputs.size = steps) (hc : ProverAsm.Model.KeccakGkr.Witness.WrittenBy (packLog steps) inputs col)
    (he : Entry c) (hp : ptLen c = packLog steps + 1) (h1600 : c.output.weights.length = 1600) (hg : c.sp.ground = none) (hd : c.w.shape.depth ≤ keccakDepth) {i : Nat} {cl : KeccakClaim} {sp : Sponge} {pf : List UInt8}
    (h : Layered c stageLayer i cl sp pf) :
    cl.point.length = packLog steps + 1 ∧ cl.weights.length = 1600 ∧ cl.mu.length = 16 ∧ sp.ground = none ∧ pf.length ≤ c.pf.length + 24 + i * (24 * (4 * (packLog steps + 1) + 5 * keccakLocalBits + 50)) := by
  induction h with
  | first =>
    refine ⟨?_, h1600, muM_length he, (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans (sp1_ground hg), ?_⟩
    · exact (pointM_length he).trans hp
    · rw [List.length_append, ProverX64V3Clmul.KeccakGkr.StepSums.toBytes_length]; omega
  | @next i cl cl' sp sp' pf pf' _ hi hl ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    rw [hw, stageLayer_spec fresh hs hc (by omega) h1] at hl
    obtain ⟨a1, a2, a3⟩ := layerProve_shape hl
    have a5 := layer_sent hl
    rw [h1] at a5
    refine ⟨a1.trans h1, a2, a3, drive_ground _ hl h4, ?_⟩
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact a5.trans (Nat.add_le_add_right h5 _)

end

#guard_axioms Layered.shape

end ProverX64V3Clmul.KeccakGkr.Prove
