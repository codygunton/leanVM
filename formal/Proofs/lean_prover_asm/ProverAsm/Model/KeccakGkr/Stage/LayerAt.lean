module

public import ProverAsm.Model.KeccakGkr.Stage.ProveRet
public import ProverX64V3Clmul.KeccakGkr.Prove.TailModel
import ProverAsm.Model.KeccakGkr.Layer.Pack
import ProverAsm.Script.Basic
import ProverAsm.Heavy

/-!
# The honest prover's state inside a layer of the Keccak GKR

What the specification's prover of a layer (`layerProve`, `Spec/Prover/KeccakLayer.lean`) holds at a place inside the layer, for the contracts of the machine code that stop there. Each state is built
from the pieces that the specification's script is made of:

- `layerSent`: the product polynomial's coefficients are sent, and nothing is drawn;
- `layerAt r`: the point `s` is drawn and `r` rounds of the sumcheck over the packs and segments are done;
- `layerAt_spec`: the layer is `layerAt r` and then the rest (`layerRest`), for each `r`.

The claim that the code carries from round to round is a function of this state (`LayerState.value`): at the start the product polynomial at `s` (`value_start`), then each round's polynomial at its
challenge (`value_round`).

`layerProve_shape`: the next claim has a point of the same length, 1600 weights and 16 instance weights, so the next layer can start from it.
-/

namespace ProverAsm.Model.KeccakGkr.Stage

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)

@[expose] public section

/-- The prover inside a layer: the point `s`, the challenges of the rounds so far in the order of the draws, the packs' states folded at them. -/
structure LayerState where
  s : E
  rs : List E
  st : PackState

/-- The sumcheck's rounds over the coordinates `cs` of the claim's point, at the point `s`. -/
def packRounds (claim : KeccakClaim) (s : E) (cs : List E) (st : PackState) : Script (List E × PackState) :=
  sumcheckBy (packRound (sumE (keccakInstanceWeights s)) claim.weights.toArray) packFold (cs.map some) st

section
variable (col : Nat → K) (P d : Nat) (claim : KeccakClaim)

/-- **The product polynomial sent**: its 47 coefficients. -/
def layerSent : Script Unit := Script.sendList (gCoeffs P (layerMasks col P (11 - d)) claim.point claim.weights)

/-- **The prover of layer `d` after `r` rounds over the packs and segments**: the product polynomial sent, `s` from the challenge after it, then the rounds of the first `r` coordinates of the claim's point. -/
def layerAt (r : Nat) : Script LayerState :=
  (layerSent col P d claim).bind fun _ ↦ Script.sampleE.bind fun t ↦
    (packRounds claim (keccakLayerPoint t) (claim.point.take r) (packStart (layerMasks col P (11 - d)) (keccakInstanceWeights (keccakLayerPoint t)) claim.point)).bind fun pk ↦
      .ret ⟨keccakLayerPoint t, pk.1, pk.2⟩

/-- What the layer does after `r` of these rounds: the others, the position rounds, the three values, `β`, the next claim. -/
def layerRest (r : Nat) (x : LayerState) : Script KeccakClaim :=
  (packRounds claim x.s (claim.point.drop r) x.st).bind fun pk ↦
  (sumcheckBy (posRound (sumE (keccakInstanceWeights x.s))) posFold (List.replicate keccakLocalBits none) (posStart (pk.2.get 0) claim.weights.toArray)).bind fun ps ↦
  (Script.sendList [ps.2.t0.getD 0 0, ps.2.t1.getD 0 0, ps.2.t2.getD 0 0]).bind fun _ ↦ Script.sampleE.bind fun b ↦
  .ret ⟨ps.2.t0.getD 0 0 + b * (ps.2.t1.getD 0 0 + b * ps.2.t2.getD 0 0), keccakInstanceWeights x.s, x.rs ++ pk.1, keccakLinearTranspose (batchWeights ps.1 b)⟩

end

/-- **The claim that the state stands for**: the sum over the rows that are left, each row's χ sum at its weight. The code carries it as one scalar. -/
def LayerState.value (claim : KeccakClaim) (x : LayerState) : E :=
  Layer.fullSum (sumE (keccakInstanceWeights x.s)) claim.weights.toArray x.st

/-- The state's first row: after the last round the only one, the states at the whole point, by position. -/
def LayerState.row (x : LayerState) : List E := (List.range keccakBits).map (x.st.get 0)

end

public section

variable {col : Nat → K} {P d : Nat} {claim : KeccakClaim}

/-- A script that sends, draws and runs a sumcheck, cut inside the sumcheck. -/
theorem cut_sumcheck {β : Type} (A : Script Unit) (pt : E → E) (round : E → PackState → List E) (m1 m2 : List (Option E)) (st : E → PackState) (k : E → List E → PackState → Script β) :
    (A.bind fun _ ↦ Script.sampleE.bind fun t ↦ (sumcheckBy (round (pt t)) packFold (m1 ++ m2) (st (pt t))).bind fun pk ↦ k (pt t) pk.1 pk.2) =
      (A.bind fun _ ↦ Script.sampleE.bind fun t ↦ (sumcheckBy (round (pt t)) packFold m1 (st (pt t))).bind fun pk ↦ .ret (⟨pt t, pk.1, pk.2⟩ : LayerState)).bind
        fun x ↦ (sumcheckBy (round x.s) packFold m2 x.st).bind fun pk ↦ k x.s (x.rs ++ pk.1) pk.2 := by
  simp only [Script.bind_assoc, Script.ret_bind, Layer.sumcheckBy_append]

/-- **The specification's layer is `layerAt r` and then the rest.** -/
theorem layerAt_spec (r : Nat) : layerProve col P d claim = (layerAt col P d claim r).bind (layerRest claim r) := by
  have h := cut_sumcheck (Script.sendList (gCoeffs P (layerMasks col P (11 - d)) claim.point claim.weights)) keccakLayerPoint
    (fun s ↦ packRound (sumE (keccakInstanceWeights s)) claim.weights.toArray) ((claim.point.take r).map some) ((claim.point.drop r).map some)
    (fun s ↦ packStart (layerMasks col P (11 - d)) (keccakInstanceWeights s) claim.point) fun s rs st ↦
      (sumcheckBy (posRound (sumE (keccakInstanceWeights s))) posFold (List.replicate keccakLocalBits none) (posStart (st.get 0) claim.weights.toArray)).bind fun ps ↦
      (Script.sendList [ps.2.t0.getD 0 0, ps.2.t1.getD 0 0, ps.2.t2.getD 0 0]).bind fun _ ↦ Script.sampleE.bind fun b ↦
      Script.ret (⟨ps.2.t0.getD 0 0 + b * (ps.2.t1.getD 0 0 + b * ps.2.t2.getD 0 0), keccakInstanceWeights s, rs, keccakLinearTranspose (batchWeights ps.1 b)⟩ : KeccakClaim)
  rw [← List.map_append, List.take_append_drop] at h
  exact h

/-- **At the start the claim is the product polynomial at `s`.** -/
theorem value_start (hlen : claim.point.length = P + 1) (s : E) :
    LayerState.value claim ⟨s, [], packStart (layerMasks col P (11 - d)) (keccakInstanceWeights s) claim.point⟩ =
      polyEval (gCoeffs P (layerMasks col P (11 - d)) claim.point claim.weights) s :=
  (Layer.polyEval_gCoeffs s P _ claim.point claim.weights hlen fun z hz ↦ by
    rw [layerMasks, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hz, Option.getD_some, packMasks]
    exact Array.size_ofFn).symm

/-- **After a round the claim is the round's polynomial at its challenge.** -/
theorem value_round (x : LayerState) (c : E) :
    LayerState.value claim ⟨x.s, x.rs ++ [c], packFold x.st c⟩ = polyEval (packRound (sumE (keccakInstanceWeights x.s)) claim.weights.toArray x.st) c :=
  (Layer.polyEval_packRound _ _ _ _).symm

/-- A sumcheck draws one challenge for each mode. -/
theorem drive_sumcheck_length {σ : Type} (round : σ → List E) (fold : σ → E → σ) : ∀ (ms : List (Option E)) (st : σ) {sp sp' : Sponge} {pf pf' : List UInt8} {x : List E × σ},
    drive (sumcheckBy round fold ms st) sp pf = some (x, sp', pf') → x.1.length = ms.length
  | [], _, _, _, _, _, _, h => by cases h; rfl
  | m :: ms, st, sp, sp', pf, pf', x, h => by
    simp only [sumcheckBy, drive_bind] at h
    obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨c, sp2, pf2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨y, sp3, pf3⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
    have := drive_sumcheck_length round fold ms _ hy
    cases h
    simp [this]

/-- **`layerAt r` has `r` challenges**, so a prover that leaves out a round, or makes one more, is not in this state. -/
theorem layerAt_length {r : Nat} (hr : r ≤ claim.point.length) {sp sp' : Sponge} {pf pf' : List UInt8} {x : LayerState}
    (h : drive (layerAt col P d claim r) sp pf = some (x, sp', pf')) : x.rs.length = r := by
  simp only [layerAt, drive_bind] at h
  obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, sp2, pf2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨y, sp3, pf3⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
  have := drive_sumcheck_length _ _ _ _ hy
  cases h
  simpa [hr] using this

theorem length_instanceWeights (s : E) : (keccakInstanceWeights s).length = 16 := by
  rw [keccakInstanceWeights, List.length_map]
  rfl

/-- **The next claim has the shape of this one**: a point of the same length, 1600 weights, 16 instance weights. -/
theorem layerProve_shape {sp sp' : Sponge} {pf pf' : List UInt8} {c : KeccakClaim} (h : drive (layerProve col P d claim) sp pf = some (c, sp', pf')) :
    c.point.length = claim.point.length ∧ c.weights.length = 1600 ∧ c.mu.length = 16 := by
  rw [layerAt_spec claim.point.length, drive_bind] at h
  obtain ⟨⟨x, sp1, pf1⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
  have hl := layerAt_length le_rfl hx
  simp only [layerRest, drive_bind] at h
  obtain ⟨⟨y, sp2, pf2⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨z, sp3, pf3⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨_, sp4, pf4⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b, sp5, pf5⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  have hy := drive_sumcheck_length _ _ _ _ hy
  cases h
  refine ⟨by simp [hl, hy], ?_, ?_⟩
  · simp [keccakLinearTranspose, keccakBits]
  · exact length_instanceWeights _

/-- **The layer that the code's model runs is the specification's**, on the witness that `from_committed` makes of the committed column. -/
theorem stageLayer_spec {steps : Nat} {c : Array K} (fresh : Witness.Buf) {inputs : Array LeanVM.Semantics.KeccakState} (hsize : inputs.size = steps)
    (h : Witness.WrittenBy (packLog steps) inputs c) {d : Nat} (hd : d < keccakDepth) {claim : KeccakClaim} (hc : claim.point.length = packLog steps + 1) :
    stageLayer (stageWitness steps c fresh) d claim = layerProve (fun n ↦ c.getD n 0) (packLog steps) d claim :=
  stageLayer_eq (layerEnds_of fresh hsize h) d hd claim hc

#guard_axioms layerAt_spec
#guard_axioms value_start
#guard_axioms value_round
#guard_axioms layerAt_length
#guard_axioms layerProve_shape
#guard_axioms stageLayer_spec

end

end ProverAsm.Model.KeccakGkr.Stage
