module

public import ProverAsm.Model.Whir.StackOpen.Build

/-!
# The shape of the opening's terms

`TermsShape`: the sizes and the ranges that the code of `Terms::lift` and `Terms::project` takes for granted. Its bounds
checks and slices stop at a panic without them. `LiftPre` and `ProjectPre` say nothing on the shape.

`initialBasis_shape`: the model's `initialBasis` has the shape. Its premises are facts of the opening: a lane has at
least `2^3` and at most `2^63` words, no more than the stack, each claim has a scale, and the ring claims' offset is
a multiple of each claim's length.
-/

namespace ProverAsm.Contract.Whir

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Whir.StackOpen

@[expose] public section

/-- **The shape of the terms**: whole eights in a block, a `γ` of `nBlocks` entries for each claim, the patterns'
claims below the count, their tables a block long, a ring's `192` terms in the row, and its window in the lane. -/
structure TermsShape (T : Terms) : Prop where
  low3 : 3 ≤ T.lowVars
  low : T.lowVars ≤ T.laneVars
  lane : T.laneVars ≤ 63
  gamma : T.gamma.size = T.ranges.length * T.nBlocks
  claims : ∀ p ∈ T.patterns, ∀ c ∈ p.claims, c < T.ranges.length
  table : ∀ p ∈ T.patterns, p.low.size = 2 ^ T.lowVars
  active : ∀ p ∈ T.patterns, p.active.size = T.nBlocks
  ringTerms : ∀ r ∈ T.rings, r.first + degreeE ≤ T.nTerms
  ringWindow : ∀ r ∈ T.rings, r.xOffset + 2 ^ min r.point.length T.laneVars ≤ 2 ^ T.laneVars
  ringFold : ∀ r ∈ T.rings, r.fold.size = 2 ^ T.lowVars
  ringHi : ∀ r ∈ T.rings, r.eHi.size = T.nBlocks

end

public section

/-- Every pattern of the claims' loop has `lowVars` factors. -/
theorem patterns_length (logN laneVars lowVars : Nat) (h1 : lowVars ≤ laneVars) (h2 : laneVars ≤ logN)
    (full : List (PointClaim × E)) :
    ∀ p ∈ (full.zipIdx.foldl (claimStep logN laneVars lowVars) (#[], #[], [])).2.2, p.factors.length = lowVars := by
  refine foldl_zipIdx_inv full (fun _ (st : ClaimsState) ↦ ∀ p ∈ st.2.2, p.factors.length = lowVars) _
    (fun k hk st hI ↦ ?_) _ fun p hp ↦ absurd hp List.not_mem_nil
  obtain ⟨gamma, lanes, patterns⟩ := st
  generalize full[k] = x
  obtain ⟨pc, lam⟩ := x
  have hlen := (splitFactors_length lowVars laneVars (pointFactors pc.lowPoint pc.offset logN) h1
    (by rw [length_pointFactors]; exact h2)).1
  simp only [splitFactors] at hlen
  simp only at hI
  simp only [claimStep, splitFactors]
  split
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hp
    have := hI _ (List.getElem_mem hj)
    split <;> exact this
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hI p hp
    · rw [List.mem_singleton.1 hp]
      exact hlen

/-- A window of `2^p` words at a multiple of `2^p` lies in its lane. -/
theorem window_le {offset p v : Nat} (h : 2 ^ p ∣ offset) : offset % 2 ^ v + 2 ^ min p v ≤ 2 ^ v := by
  rcases Nat.le_total p v with hp | hp
  · obtain ⟨q, rfl⟩ := h
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.min_eq_left hp, Nat.pow_add, Nat.mul_mod_mul_left, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.two_pow_pos _))
  · rw [Nat.min_eq_right hp, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hp) h), Nat.zero_add]

/-- **`initialBasis`'s terms have the shape.** -/
theorem initialBasis_shape (stack : Array K) (logN laneVars : Nat) (claims : List PointClaim) (lambdas : List E)
    (ringOffset : Nat) (weights : List RingWeight) (h3 : 3 ≤ laneVars) (hN : laneVars ≤ logN) (h63 : laneVars ≤ 63)
    (hlen : lambdas.length = claims.length) (hoff : ∀ w ∈ weights, 2 ^ w.point.length ∣ ringOffset) :
    TermsShape (initialBasis stack logN laneVars claims lambdas ringOffset weights).terms := by
  obtain ⟨m, hm⟩ : ∃ m, m = min laneVars lowVarsMax := ⟨_, rfl⟩
  have hml : m ≤ laneVars := by omega
  have hm3 : 3 ≤ m := by unfold lowVarsMax at hm; omega
  have hz : (List.zip claims lambdas).length = claims.length := by simp [hlen]
  have hC := claimsLoop logN laneVars m (List.zip claims lambdas) hml hN
  have hP := patterns_length logN laneVars m hml hN (List.zip claims lambdas)
  rw [hz] at hC
  have hR := ringsLoop logN laneVars m claims.length ringOffset
    ((List.zip claims lambdas).zipIdx.foldl (claimStep logN laneVars m) (#[], #[], [])).2.1 weights hml hN hC.lanes_size
  have hr : ∀ r ∈ (weights.zipIdx.foldl (ringStep logN laneVars m claims.length ringOffset) ([],
      ((List.zip claims lambdas).zipIdx.foldl (claimStep logN laneVars m) (#[], #[], [])).2.1)).1,
      ∃ i, i < weights.length ∧ r = ringOf logN laneVars m claims.length ringOffset (weights.getD i default) i := by
    intro r hr
    rw [hR.rings_eq] at hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact ⟨i, List.mem_range.1 hi, rfl⟩
  have hsplit := fun (pt : List E) ↦ splitFactors_length m laneVars (pointFactors pt ringOffset logN) hml
    (by rw [length_pointFactors]; exact hN)
  have hnR := congrArg List.length hR.rings_eq
  rw [List.length_map, List.length_range] at hnR
  simp only [initialBasis, ← hm]
  constructor
  · exact hm3
  · exact hml
  · exact h63
  · simp only [Terms.nBlocks, List.length_map, List.length_range]
    exact hC.gamma_size
  · intro p hp c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp only [List.length_map, List.length_range]
    exact (hC.pat_claims q hq c hc).1
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp only [hC.pat_low q hq, size_table, hP q hq]
  · intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    simp only [Array.size_ofFn, Terms.nBlocks]
    rw [hm]
  · intro r h
    obtain ⟨i, hi, rfl⟩ := hr r h
    simp only [ringOf, Terms.nTerms, List.length_map, List.length_range, hnR, degreeE]
    omega
  · intro r h
    obtain ⟨i, hi, rfl⟩ := hr r h
    simp only [ringOf]
    refine window_le (hoff _ ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  · intro r h
    obtain ⟨i, -, rfl⟩ := hr r h
    simp only [ringOf, size_table, (hsplit _).1]
  · intro r h
    obtain ⟨i, -, rfl⟩ := hr r h
    simp only [ringOf, size_table, (hsplit _).2.1, Terms.nBlocks]

end

end ProverAsm.Contract.Whir
