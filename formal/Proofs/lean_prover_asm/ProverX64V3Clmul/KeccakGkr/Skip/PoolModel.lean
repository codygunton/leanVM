module

public import ProverX64V3Clmul.KeccakGkr.Skip.Pool
public import ProverX64V3Clmul.KeccakGkr.Skip.Effect
public import ProverAsm.Model.KeccakGkr.Clmul.LayerLink
import ProverAsm.Heavy

/-!
# A slot's totals do not depend on what its box held before

A task's block of sums starts from zero, and its words are those of the scalar reference (`get_run`), so a task adds the same words to the totals whatever the box held.

- `skipTask_congr`, `claim_congr`: two states with the weights of `SkipBlock::new` and the same totals' words have the same totals' words after a task, and after a claim.
- `SlotHolds.same`, `SlotHolds.of_same`: what a slot holds fixes these words, and they are all that it holds of a state.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64
open ProverAsm.Runtime hiding Placed
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul ProverX64V3Clmul.Runtime

@[expose] public section

/-- **Two states that a slot cannot tell apart**: the weights of `SkipBlock::new` on `ws`, and the same totals' words. -/
def Alike (ws : Array (ℕ → BitVec 64)) (a b : SkipBlock × (ℕ → ℕ → BitVec 64)) : Prop :=
  a.1.weights = (SkipBlock.new ws).weights ∧ b.1.weights = (SkipBlock.new ws).weights ∧ ∀ i < 65, ∀ t < 7, a.2 i t = b.2 i t

end

public section

/-- `add_mul` on two sums with the same words. -/
theorem addMul_congr {acc acc' a b : ℕ → BitVec 64} (h : ∀ t < 7, acc t = acc' t) : ∀ t < 7, addMul 4 3 acc a b t = addMul 4 3 acc' a b t :=
  wordsPoly_inj (by rw [wordsPoly_addMul (by decide), wordsPoly_addMul (by decide), wordsPoly_congr h])

theorem skipTask_congr {W : Layer.LayerWitness} {step : ℕ} {blocks : ℕ → ℕ → ℕ → BitVec 64} {gs : ℕ → ℕ → BitVec 64} {ws : Array (ℕ → BitVec 64)} (hws : 1600 ≤ ws.size)
    {a b : SkipBlock × (ℕ → ℕ → BitVec 64)} (h : Alike ws a b) (t : ℕ) : Alike ws (skipTask W step blocks gs a t) (skipTask W step blocks gs b t) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a1, a2⟩ := skipTask_eq W step blocks gs a t
  obtain ⟨b1, b2⟩ := skipTask_eq W step blocks gs b t
  refine ⟨by rw [a1, run_weights, h1], by rw [b1, run_weights, h2], fun i hi ↦ ?_⟩
  have e : ∀ hh < 2, ∀ bl, getW (a.1.run embedR bl) (slot hh i) = getW (b.1.run embedR bl) (slot hh i) := fun hh hh2 bl ↦ by
    unfold getW
    rw [get_run embedR bl ws hws a.1 h1 (slot_lt hh2 hi), get_run embedR bl ws hws b.1 h2 (slot_lt hh2 hi)]
  rw [a2 i hi, b2 i hi, e 0 (by decide), e 1 (by decide)]
  exact addMul_congr (addMul_congr (h3 i hi))

theorem claim_congr {M : SkipModel} (hws : 1600 ≤ M.ws.size) {a b : SkipBlock × (ℕ → ℕ → BitVec 64)} (h : Alike M.ws a b) (c : Claim) :
    Alike M.ws (M.claim a c) (M.claim b c) := by
  unfold SkipModel.claim
  generalize List.range' c.start (c.stop - c.start) = l
  induction l generalizing a b with
  | nil => exact h
  | cons t l ih => exact ih (skipTask_congr hws h t)

/-- The claims keep the weights. -/
theorem after_weights (M : SkipModel) (ks : List Claim) : (M.after ks).1.weights = (SkipBlock.new M.ws).weights := by
  unfold SkipModel.after
  have : ∀ (st : SkipBlock × (ℕ → ℕ → BitVec 64)), (ks.foldl M.claim st).1.weights = st.1.weights := by
    induction ks with
    | nil => exact fun _ ↦ rfl
    | cons c ks ih => exact fun st ↦ (ih _).trans (foldl_skipTask_weights _ _ _ _ _ _)
  exact this _

theorem after_append (M : SkipModel) (ks : List Claim) (c : Claim) : M.after (ks ++ [c]) = M.claim (M.after ks) c := by simp [SkipModel.after]

section
variable [Kraken.Labels] {E : SkipEnv} {w : Nat} {d : DataMem} {ws : Array (ℕ → BitVec 64)} {a b : SkipBlock × (ℕ → ℕ → BitVec 64)}

theorem SlotHolds.same (ha : SlotHolds E w a d) (hb : SlotHolds E w b d) (h1 : a.1.weights = (SkipBlock.new ws).weights) (h2 : b.1.weights = (SkipBlock.new ws).weights) :
    Alike ws a b := ⟨h1, h2, fun i hi t ht ↦ BitVec.eq_of_toNat_eq ((ha.tot i hi t ht).2.symm.trans (hb.tot i hi t ht).2)⟩

theorem SlotHolds.of_same (ha : SlotHolds E w a d) (h : Alike ws a b) : SlotHolds E w b d :=
  { ha with
    weights := fun c hc j hj ↦ by rw [h.2.1, ← h.1]; exact ha.weights c hc j hj
    tot := fun i hi t ht ↦ by rw [← h.2.2 i hi t ht]; exact ha.tot i hi t ht }

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
