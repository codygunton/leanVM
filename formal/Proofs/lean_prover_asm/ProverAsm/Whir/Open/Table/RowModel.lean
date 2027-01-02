module

public import ProverAsm.Whir.Open.Table.Room
public import ProverAsm.Model.RingSwitch.Bits
public import ProverAsm.Field.F192Lanes
import ProverAsm.Whir.Open.Claims.Model
import ProverAsm.Model.Whir.StackOpen.Weight
import ProverAsm.Heavy

/-!
# The elements of the basis's table

- `table_size`: the table has `cellCount` elements. `table_claim`: element `c` of row `l` is the lanes' factor of claim `c`. `table_ring`: element `w` of the ring in row `l` is the ring's map at the basis element `w` times the ring's factor of the row.
- `apply_words`: the ring's map, as the code computes it: the sum of the weights of the set bits (`bitSum`), word by word. `bitSum_step`: the lowest set bit off.
-/

namespace ProverAsm.Whir.Open.Table

open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Model.Whir.StackOpen ProverAsm.Whir.Open.RingTerms ProverAsm.Statement.Whir.X64
open ProverAsm.Field.Lanes
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- The ring's factor of row `l`. -/
def ringFactor (a : OpenArgs) (l : Nat) : E := (openLanes a).getD (64 * a.rest.length + l) 0

/-- The sum of the weights from `o` on at the set bits of a word. -/
def bitSum (W : Array E) (o : Nat) (x : BitVec 64) : E := ∑ i ∈ Finset.range 64, if x.getLsbD i then W.getD (o + i) 0 else 0

end

public section

/-! ## The table -/

/-- The size of the table of `initial_basis`, and its elements. -/
theorem basis_cells (stack : Array K) (logN laneVars : Nat) (claims : List PointClaim) (lambdas : List E) (offset : Nat) (weights : List RingWeight) (hlv : laneVars ≤ logN) (hlam : lambdas.length = claims.length) :
    (initialBasis stack logN laneVars claims lambdas offset weights).a.size = 2 ^ (logN - laneVars) * (claims.length + degreeE * weights.length) ∧
      ∀ l < 2 ^ (logN - laneVars), ∀ t < claims.length + degreeE * weights.length, (initialBasis stack logN laneVars claims lambdas offset weights).a.getD (l * (claims.length + degreeE * weights.length) + t) 0 =
        rowVal (weights.zipIdx.foldl (ringStep logN laneVars (min laneVars lowVarsMax) claims.length offset)
          ([], (((List.zip claims lambdas).zipIdx).foldl (claimStep logN laneVars (min laneVars lowVarsMax)) (#[], #[], [])).2.1)).2 (logN - laneVars) claims.length l weights t := by
  simp only [initialBasis]
  set lowVars := min laneVars lowVarsMax with hlowVars
  have hlow : lowVars ≤ laneVars := Nat.min_le_left _ _
  have hC := claimsLoop logN laneVars lowVars (List.zip claims lambdas) hlow hlv
  set cl := (List.zip claims lambdas).zipIdx.foldl (claimStep logN laneVars lowVars) (#[], #[], []) with hcl
  have hflen : (List.zip claims lambdas).length = claims.length := by simp [hlam]
  rw [hflen] at hC
  have hR := ringsLoop logN laneVars lowVars claims.length offset cl.2.1 weights hlow hlv hC.lanes_size
  set rg := weights.zipIdx.foldl (ringStep logN laneVars lowVars claims.length offset) ([], cl.2.1) with hrg
  have hrlen : rg.1.length = weights.length := by rw [hR.rings_eq]; simp
  have hfirst : ∀ i (h : i < rg.1.length), rg.1[i].first = claims.length + degreeE * i := fun i h ↦ by
    simp only [hR.rings_eq, List.getElem_map, List.getElem_range, ProverAsm.Model.Whir.StackOpen.ringOf]
  have hrow := fun l ↦ aRow_getD rg.2 (logN - laneVars) claims.length weights.length l weights rg.1 rfl hrlen hfirst
  have hA := flatMap_range_getD (claims.length + degreeE * weights.length) (aRow rg.2 (logN - laneVars) claims.length (claims.length + degreeE * weights.length) weights rg.1) (fun l ↦ (hrow l).1) (2 ^ (logN - laneVars))
  simp only [Terms.nTerms, List.length_map, List.length_range, hrlen]
  exact ⟨hA.1, fun l hl t ht ↦ (hA.2 l hl t ht).trans ((hrow l).2 t ht)⟩

variable {a : OpenArgs}

/-- The table of the opening. -/
theorem table_cells (h : 16 ≤ a.μ) : (openBasis a).a.size = cellCount a ∧ ∀ l < 64, ∀ t < rowLen a, (openBasis a).a.getD (rowLen a * l + t) 0 = rowVal (openLanes a) 6 a.rest.length l [openRing a] t := by
  have hl : openLane a = a.μ - 6 := rfl
  have h6 : a.μ - openLane a = 6 := by omega
  have hp : (openPoints a).length = a.rest.length := by rw [openPoints, List.length_map]
  have hlow : min (openLane a) lowVarsMax = lowVarsMax := by unfold lowVarsMax; omega
  have hlam : ((openPowers a).drop 1).length = (openPoints a).length := by rw [List.length_drop, Claims.powers_length, hp]; omega
  have hc := basis_cells a.stack.toArray a.μ (openLane a) (openPoints a) ((openPowers a).drop 1) (ringOffset a.μ a.layout) [openRing a] (by omega) hlam
  rw [h6, hp, hlow] at hc
  exact ⟨hc.1, fun l hl t ht ↦ by rw [Nat.mul_comm]; exact hc.2 l hl t ht⟩

theorem table_claim (h : 16 ≤ a.μ) {l c : Nat} (hl : l < 64) (hc : c < a.rest.length) : (openBasis a).a.getD (rowLen a * l + c) 0 = (openLanes a).getD (64 * c + l) 0 := by
  rw [(table_cells h).2 l hl c (by unfold rowLen; omega), rowVal, ite_eq_left hc, Nat.mul_comm c, show 2 ^ 6 = 64 from rfl]

theorem table_ring (h : 16 ≤ a.μ) {l w : Nat} (hl : l < 64) (hw : w < 192) : (openBasis a).a.getD (rowLen a * l + a.rest.length + w) 0 = (openRing a).apply (coordinateBasis w * ringFactor a l) := by
  have e1 : a.rest.length + w - a.rest.length = w := by omega
  rw [Nat.add_assoc, (table_cells h).2 l hl _ (by unfold rowLen; omega), rowVal, ite_eq_right (by omega), e1, show w / degreeE = 0 from Nat.div_eq_of_lt hw, show w % degreeE = w from Nat.mod_eq_of_lt hw, Nat.add_zero, Nat.mul_comm a.rest.length]
  rfl

/-- Where the ring's factor of a row is 0, so are the ring's elements. -/
theorem table_ring_zero (h : 16 ≤ a.μ) {l w : Nat} (hl : l < 64) (hw : w < 192) (h0 : ringFactor a l = 0) : (openBasis a).a.getD (rowLen a * l + a.rest.length + w) 0 = 0 := by
  rw [table_ring h hl hw, h0, mul_zero, apply_zero]

/-! ## The ring's map by set bits -/

theorem bitSum_zero (W : Array E) (o : Nat) : bitSum W o 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp

/-- **The lowest set bit.** -/
theorem bitSum_step (W : Array E) (o : Nat) {x : BitVec 64} (h : x ≠ 0) : bitSum W o x = W.getD (o + x.ctz.toNat) 0 + bitSum W o (x &&& (x - 1#64)) := by
  have hc : x.ctz.toNat ∈ Finset.range 64 := Finset.mem_range.mpr (BitVec.ctz_lt_iff_ne_zero.mpr h)
  unfold bitSum
  rw [← Finset.add_sum_erase _ _ hc, ← Finset.add_sum_erase (Finset.range 64) (fun i ↦ if (x &&& (x - 1#64)).getLsbD i then W.getD (o + i) 0 else 0) hc]
  simp only [ProverAsm.Model.RingSwitch.getLsbD_and_sub_one h, BitVec.getLsbD_true_ctz_of_ne_zero h, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add]
  refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hne : (i != x.ctz.toNat) = true := by simpa using (Finset.mem_erase.mp hi).1
  rw [hne, Bool.and_true]

/-- **The ring's map, word by word.** -/
theorem apply_words (rw : RingWeight) (v : E) : rw.apply v = bitSum rw.weights 0 (lw0 v) + bitSum rw.weights 64 (lw1 v) + bitSum rw.weights 128 (lw2 v) := by
  have hb : ∀ j < 3, ∀ i < 64, eBit v (64 * j + i) = (limbAt v j).toBitVec.getLsbD i := fun j _ i hi ↦ by
    unfold eBit
    rw [show (64 * j + i) / 64 = j by omega, show (64 * j + i) % 64 = i by omega, K.testBit_lane_toNat]
  rw [apply_eq_sum, show degreeE = 64 + 64 + 64 from rfl, Finset.sum_range_add, Finset.sum_range_add]
  unfold bitSum
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
  · have := hb 0 (by decide) i (Finset.mem_range.mp hi)
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [this, Nat.zero_add]
    rfl
  · rw [show 64 + i = 64 * 1 + i from rfl, hb 1 (by decide) i (Finset.mem_range.mp hi)]
    rfl
  · rw [show 64 + 64 + i = 64 * 2 + i from rfl, hb 2 (by decide) i (Finset.mem_range.mp hi)]
    rfl

/-- The words of a basis element. -/
theorem basis_words {w : Nat} : lw0 (coordinateBasis w) = (if w / 64 = 0 then 1#64 <<< (w % 64) else 0) ∧ lw1 (coordinateBasis w) = (if w / 64 = 1 then 1#64 <<< (w % 64) else 0) ∧
    lw2 (coordinateBasis w) = if w / 64 = 2 then 1#64 <<< (w % 64) else 0 := by
  have h : ∀ i : Fin 64, (K.ofBits (2 ^ i.val)).lane.toBitVec = 1#64 <<< i.val := by decide +kernel
  have h' := h ⟨w % 64, Nat.mod_lt _ (by decide)⟩
  have hz : (0 : K).lane.toBitVec = 0 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> unfold coordinateBasis <;> [show (ite _ _ _ : K).lane.toBitVec = _; show (ite _ _ _ : K).lane.toBitVec = _; show (ite _ _ _ : K).lane.toBitVec = _] <;> split <;> first | exact h' | exact hz

end

#guard_axioms table_cells
#guard_axioms apply_words
#guard_axioms bitSum_step
#guard_axioms basis_words

end ProverAsm.Whir.Open.Table
