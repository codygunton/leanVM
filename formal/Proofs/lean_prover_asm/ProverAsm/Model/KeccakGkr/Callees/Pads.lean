module

public import ProverAsm.Model.KeccakGkr.Callees.Model
public import ProverAsm.Script.Basic

/-!
# `prove_layer` on words: the padding rows it reads, and the claim it returns

`prove_layer` reads the scratch's padding rows only through `Layer::table` (`tablePadsW`). A
witness with a padding block (`written < nBlocks`) has them rewritten there before any read, so the
layer does not depend on the rows it finds (`proveLayerW_pads`). A witness without one never writes
them, so they stay as `Scratch::new` made them: zero (the machine-code contract carries that).

`returns_proveLayerW_shape`: the claim a layer returns has as many coordinates as the claim it
took (`SKIP` bit rounds, then one round per later coordinate), `BITS` weights and `16` instance
weights (`mu_at`), which `prove_layer`'s next call needs.
-/

namespace ProverAsm.Model.KeccakGkr.Callees

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Clmul ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Model.KeccakGkr.Layer (RoundData LayerWitness skipVars)

public section

/-! ## The padding rows -/

/-- `Layer::table`'s padding rows do not read the scratch's rows when the witness has a padding
block. -/
theorem tablePadsW_of_lt {W : LayerWitness} (h : W.written < W.shape.nBlocks) (p q : Array WRow)
    (tb : ℕ → ℕ → Limbs) (s : E) (rounds : List ℕ) (challenges : List E) :
    tablePadsW tb s W rounds challenges p = tablePadsW tb s W rounds challenges q := by
  simp only [tablePadsW, h, ↓reduceIte]

/-- `Layer::table` on words does not read the scratch's rows when the witness has a padding block. -/
theorem tablePassW_of_lt {W : LayerWitness} (h : W.written < W.shape.nBlocks) (p q : Array WRow)
    (tb : ℕ → ℕ → Limbs) (s : E) (rounds : List ℕ) (rd : RoundData) (challenges point : List E)
    (layout : Layer.Rows) :
    tablePassW tb s W rounds rd challenges point layout p =
      tablePassW tb s W rounds rd challenges point layout q := by
  simp only [tablePassW, tablePadsW_of_lt h p q]

/-- **`prove_layer` on words does not read the scratch's padding rows** when the witness has a
padding block. -/
theorem proveLayerW_pads {W : LayerWitness} (h : W.written < W.shape.nBlocks) (p q : Array WRow)
    (step : ℕ) (claim : KeccakClaim) :
    proveLayerW W p step claim = proveLayerW W q step claim := by
  simp only [proveLayerW, packPhaseW, tablePassW, tablePadsW_of_lt h p q]

/-! ## The claim a layer returns -/

/-- A returned value of `ret a` is `a`. -/
theorem returns_ret_eq {α : Type} {a b : α} (h : Script.Returns (Script.ret a) b) : b = a := by
  cases h; rfl

/-- The bit-level rounds add one coordinate per round. -/
theorem returns_skipRounds (point : List E) :
    ∀ (is : List ℕ) (st st' : Array E × E × List E),
      Script.Returns (Layer.skipRounds point is st) st' → st'.2.2.length = st.2.2.length + is.length
  | [], st, st', h => by cases h; rfl
  | i :: is, ⟨sums, v, pt⟩, st', h => by
    simp only [Layer.skipRounds] at h
    obtain ⟨⟨c, v'⟩, -, h⟩ := Script.returns_bind h
    rw [returns_skipRounds point is _ _ h]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The tail's rounds add one coordinate per round. -/
theorem returns_tailRoundsW (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (pads : Array WRow) :
    ∀ (rs : List E) (st st' : TailStateW),
      Script.Returns (tailRoundsW tb s rd pads rs st) st' → st'.point.length = st.point.length + rs.length
  | [], st, st', h => by cases h; rfl
  | r :: rest, st, st', h => by
    simp only [tailRoundsW] at h
    obtain ⟨⟨ch, value⟩, -, h⟩ := Script.returns_bind h
    have key : ∀ st₁ : TailStateW, st₁.point = st.point ++ [ch] →
        Script.Returns (tailRoundsW tb s rd pads rest st₁) st' →
          st'.point.length = st.point.length + (r :: rest).length := fun st₁ hp h ↦ by
      rw [returns_tailRoundsW tb s rd pads rest st₁ st' h, hp]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    split at h
    · split at h
      · exact key _ rfl h
      · exact key _ rfl h
    · exact key _ rfl h

/-- `mu_at`: sixteen instance weights. -/
theorem muAt_length (s : E) : (Layer.muAt s).length = 16 := by
  simp only [Layer.muAt, List.length_map]
  rfl

/-- `linear_transpose`: a weight per bit position. -/
theorem linearTranspose_length (w : Array E) : (Layer.linearTranspose w).length = keccakBits := by
  simp only [Layer.linearTranspose, List.length_map, List.length_range]

/-- **The claim a layer returns**, from a claim of at least `SKIP` coordinates: as many
coordinates, `BITS` weights and `16` instance weights. -/
theorem returns_proveLayerW_shape {W : LayerWitness} {pads : Array WRow} {step : ℕ}
    {claim claim' : KeccakClaim} (hc : skipVars ≤ claim.point.length)
    (h : Script.Returns (proveLayerW W pads step claim) claim') :
    claim'.point.length = claim.point.length ∧ claim'.weights.length = keccakBits ∧
      claim'.mu.length = 16 := by
  simp only [proveLayerW] at h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨⟨point, row⟩, hpk, h⟩ := Script.returns_bind h
  -- the point: the bit rounds' then the tail's
  have hpt : point.length = claim.point.length := by
    simp only [packPhaseW] at hpk
    obtain ⟨⟨sums, value, pt⟩, hsk, hpk⟩ := Script.returns_bind hpk
    obtain ⟨st, hst, hpk⟩ := Script.returns_bind hpk
    cases hpk
    have h1 := returns_skipRounds _ _ _ _ hsk
    have h2 := returns_tailRoundsW _ _ _ _ _ _ _ hst
    simp only [List.length_nil, List.length_range, skipVars, Nat.zero_add] at h1
    rw [h2]
    simp only [h1, List.length_drop, skipVars]
    simp only [skipVars] at hc
    omega
  simp only [Layer.finishLayer] at h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain ⟨_, -, h⟩ := Script.returns_bind h
  obtain rfl := returns_ret_eq h
  refine ⟨?_, ?_, ?_⟩
  · exact hpt
  · dsimp only
    rw [linearTranspose_length]
  · exact muAt_length _

end

end ProverAsm.Model.KeccakGkr.Callees
