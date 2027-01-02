module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Model
import ProverAsm.Model.Gkr.Vertical.Base
import ProverX64V3Clmul.KeccakGkr.StepSums.Job
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Transcript.X64Tier.AddRoot.Store

/-!
# The transcript's sponge and length after the rounds of a layer

- `drive_ground`: a script without a grind leaves no grind's challenge waiting;
- `at_sent`: after `r` rounds of a layer the proof has at most `24 · (47 + 3 r)` bytes more.

The calls on the transcript ask for both.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open ProverAsm.Statement.Transcript
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerAt packRounds layerSent packLog)
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs)

public section

theorem drive_ground {α : Type} : ∀ (S : Script α) {sp sp' : Sponge} {pf pf' : List UInt8} {x : α}, drive S sp pf = some (x, sp', pf') → sp.ground = none → sp'.ground = none
  | .ret _, _, _, _, _, _, h, h0 => by cases h; exact h0
  | .send x k, _, _, _, _, _, h, h0 => drive_ground k h ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans h0)
  | .sample k, sp, _, _, _, _, h, _ => drive_ground (k _) h (ProverAsm.Transcript.X64Tier.sampled_ground sp)
  | .grind _, _, _, _, _, _, h, _ => by cases h
  | .commit _ _, _, _, _, _, _, h, _ => by cases h
  | .query _, _, _, _, _, _, h, _ => by cases h

theorem drive_sendList : ∀ (xs : List E) {sp sp' : Sponge} {pf pf' : List UInt8} {u : Unit}, drive (Script.sendList xs) sp pf = some (u, sp', pf') → pf'.length = pf.length + 24 * xs.length
  | [], _, _, _, _, _, h => by cases h; simp
  | x :: xs, _, _, pf, _, _, h => by
    have := drive_sendList xs (show drive (Script.sendList xs) _ (pf ++ x.toBytes) = _ from h)
    rw [this, List.length_append, ProverX64V3Clmul.KeccakGkr.StepSums.toBytes_length, List.length_cons]
    omega

theorem drive_sumcheck_sent {σ : Type} (round : σ → List E) (fold : σ → E → σ) (hr : ∀ st, (round st).length ≤ 3) : ∀ (ms : List E) (st : σ) {sp sp' : Sponge} {pf pf' : List UInt8} {x : List E × σ},
    drive (sumcheckBy round fold (ms.map some) st) sp pf = some (x, sp', pf') → pf'.length ≤ pf.length + 24 * (3 * ms.length)
  | [], _, _, _, _, _, _, h => by cases h; simp
  | m :: ms, st, sp, sp', pf, pf', x, h => by
    simp only [List.map_cons, sumcheckBy, drive_bind] at h
    obtain ⟨⟨_, sp1, pf1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨c, sp2, pf2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨y, sp3, pf3⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
    have a1 := drive_sendList _ h1
    have a3 := drive_sumcheck_sent round fold hr ms _ hy
    have a4 : (wire (some m) (round st)).length ≤ 3 := by
      have := hr st
      simp only [wire, List.length_drop]
      omega
    have e2 : pf1 = pf2 := by cases h2; rfl
    have e3 : pf3 = pf' := by cases h; rfl
    dsimp only at a3
    subst e2 e3
    rw [List.length_cons]
    omega

variable {a : LayerArgs} {d r : Nat} {x : LayerState} {sp : Sponge} {pf : List UInt8}

theorem at_ground (h : drive (a.at_ d r) a.sponge a.proof = some (x, sp, pf)) (h0 : a.sponge.ground = none) : sp.ground = none := drive_ground _ h h0

theorem packRound_len {κ : E} {w : Array E} (st : PackState) : (packRound κ w st).length ≤ 3 := by
  refine le_of_eq (ProverAsm.Model.Gkr.length_sumCoeffs 3 _ _ fun z _ ↦ ?_)
  rw [scaleCoeffs, List.length_map]
  refine le_of_eq (ProverAsm.Model.Gkr.length_sumCoeffs 3 _ _ fun j _ ↦ ?_)
  rw [scaleCoeffs, List.length_map]
  simp [chiCoeffs]

/-- **What the proof has after `r` rounds.** -/
theorem at_sent (h : drive (a.at_ d r) a.sponge a.proof = some (x, sp, pf)) : pf.length ≤ a.proof.length + 24 * (47 + 3 * r) := by
  simp only [LayerArgs.at_, layerAt, drive_bind] at h
  obtain ⟨⟨_, sp1, pf1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, sp2, pf2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨y, sp3, pf3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
  have a1 := drive_sendList _ h1
  have hg : ∀ (P : Nat) (masks : Array (Array Nat)) (pt ws : List E), (gCoeffs P masks pt ws).length = 47 := fun P masks pt ws ↦ by
    simp [gCoeffs]
  rw [hg] at a1
  have a3 := drive_sumcheck_sent _ _ packRound_len _ _ h3
  have e2 : pf1 = pf2 := by cases h2; rfl
  have e3 : pf3 = pf := by cases h; rfl
  dsimp only at a3
  subst e2 e3
  have : (a.claim.point.take r).length ≤ r := List.length_take_le ..
  omega

end

#guard_axioms at_sent
#guard_axioms at_ground

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
