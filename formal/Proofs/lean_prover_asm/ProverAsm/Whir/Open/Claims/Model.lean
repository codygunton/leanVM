module

public import ProverAsm.Contract.Whir.OpenTerms
public import ProverAsm.Model.Whir.StackOpen.Table
import ProverAsm.Model.Whir.StackOpen.Build
import ProverAsm.Heavy

/-!
# The claims' loop on the model

`claimsAfter a i`: what the loop has after `i` claims. `claimsAfter_succ` is one claim, `after_sizes` the sizes, and `facs`, `lowF`, `midF`, `laneF` a claim's factors and their three parts.
-/

namespace ProverAsm.Whir.Open.Claims

open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Model.Whir.StackOpen
open LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- The claims with their powers and numbers, as the loop reads them. -/
def claimList (a : OpenArgs) : List ((PointClaim × E) × Nat) := (List.zip (openPoints a) ((openPowers a).drop 1)).zipIdx

/-- **The state after `i` claims**: `gamma`, the lanes' factors, the patterns. -/
def claimsAfter (a : OpenArgs) (i : Nat) : ClaimsState := ((claimList a).take i).foldl (claimStep a.μ (openLane a) lowVarsMax) (#[], #[], [])

/-- Claim `i`, and its power of the batching challenge. -/
def claimAt (a : OpenArgs) (i : Nat) : PointClaim := toPoint a.μ (a.rest.getD i default)
def scaleAt (a : OpenArgs) (i : Nat) : E := (openPowers a).getD (i + 1) 0

/-- The factors of claim `i`, and their parts: on the low bits, on the blocks' and on the lanes'. -/
def facs (a : OpenArgs) (i : Nat) : List Factor := pointFactors (claimAt a i).lowPoint (claimAt a i).offset a.μ
def lowF (a : OpenArgs) (i : Nat) : List Factor := (facs a i).take 10
def midF (a : OpenArgs) (i : Nat) : List Factor := ((facs a i).drop 10).take (openLane a - 10)
def laneF (a : OpenArgs) (i : Nat) : List Factor := ((facs a i).drop 10).drop (openLane a - 10)

/-- The elements from `lo` on, `j` of them, times `c`. -/
def scaled (L : Array E) (lo j : Nat) (c : E) : Array E := L.mapIdx fun p l ↦ if lo ≤ p ∧ p < lo + j then l * c else l

/-- The patterns after claim `i` with the low factors `low`. -/
def addClaim (ps : List Pattern) (low : List Factor) (i : Nat) : List Pattern :=
  match ps.findIdx? (·.factors == low) with
  | some k => ps.mapIdx fun j p ↦ if j = k then { p with claims := p.claims ++ [i] } else p
  | none => ps ++ [{ factors := low, claims := [i], low := table low, active := #[] }]

end

public section

variable {a : OpenArgs} {i : Nat}

theorem facs_length (a : OpenArgs) (i : Nat) : (facs a i).length = a.μ := by simp [facs, pointFactors]

theorem lowF_length (h : 16 ≤ a.μ) : (lowF a i).length = 10 := by rw [lowF, List.length_take, facs_length]; omega

theorem midF_length (h : 16 ≤ a.μ) : (midF a i).length = openLane a - 10 := by rw [midF, List.length_take, List.length_drop, facs_length]; unfold openLane; omega

theorem laneF_length (h : 16 ≤ a.μ) : (laneF a i).length = 6 := by rw [laneF, List.length_drop, List.length_drop, facs_length]; unfold openLane; omega

theorem powers_length (a : OpenArgs) : (openPowers a).length = a.rest.length + 1 := by
  rw [openPowers, LeanVM.Protocol.Verifier.powers, ProverAsm.Model.Whir.StackOpen.length_powersFrom]

theorem claimList_get (hi : i < a.rest.length) : (claimList a)[i]? = some ((claimAt a i, scaleAt a i), i) := by
  have hp : i + 1 < (openPowers a).length := by rw [powers_length]; omega
  unfold claimList claimAt scaleAt
  have hz : ((openPoints a).zip (List.drop 1 (openPowers a)))[i]? = some (toPoint a.μ (a.rest.getD i default), (openPowers a).getD (i + 1) 0) := List.getElem?_zip_eq_some.mpr ⟨?_, ?_⟩
  · rw [List.getElem?_zipIdx, hz]; simp
  · rw [openPoints, List.getElem?_map, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  · simp only [List.getElem?_drop, Nat.add_comm 1 i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]

theorem claimsAfter_zero (a : OpenArgs) : claimsAfter a 0 = (#[], #[], []) := by rw [claimsAfter, List.take_zero, List.foldl_nil]

theorem claimsAfter_all (a : OpenArgs) : claimsAfter a a.rest.length = openClaims a := by
  have : (claimList a).length = a.rest.length := by rw [claimList, List.length_zipIdx, List.length_zip, List.length_drop, powers_length, openPoints, List.length_map]; omega
  rw [claimsAfter, List.take_of_length_le (Nat.le_of_eq this)]
  rfl

/-- **One claim.** -/
theorem claimsAfter_succ (hi : i < a.rest.length) : claimsAfter a (i + 1) =
    (extendTable (claimsAfter a i).1 (midF a i), scaled (extendTable (claimsAfter a i).2.1 (laneF a i)) (claimsAfter a i).2.1.size (2 ^ (laneF a i).length) (scaleAt a i), addClaim (claimsAfter a i).2.2 (lowF a i) i) := by
  conv_lhs => rw [claimsAfter, List.take_add_one, claimList_get hi, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [← claimsAfter]
  unfold claimStep splitFactors
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  refine Array.ext (by simp only [scaled, Array.size_mapIdx]; rfl) fun p h1 h2 ↦ ?_
  have hs : p < (claimsAfter a i).2.1.size + 2 ^ (laneF a i).length := by
    have := (extendTable_getD (claimsAfter a i).2.1 (laneF a i)).1
    simp only [scaled, Array.size_mapIdx] at h2
    omega
  simp only [scaled, Array.getElem_mapIdx, hs, and_true]
  rfl

/-- **The sizes after `i` claims.** -/
structure Sizes (a : OpenArgs) (i : Nat) : Prop where
  gamma : (claimsAfter a i).1.size = i * 2 ^ (openLane a - 10)
  lanes : (claimsAfter a i).2.1.size = i * 64
  count : (claimsAfter a i).2.2.length ≤ i
  each : ∀ p ∈ (claimsAfter a i).2.2, p.factors.length = 10 ∧ p.claims.length ≤ i ∧ p.active = #[] ∧ p.low = table p.factors

theorem after_sizes (h : 16 ≤ a.μ) : ∀ {i : Nat}, i ≤ a.rest.length → Sizes a i
  | 0, _ => by
    have h0 := claimsAfter_zero a
    exact ⟨by rw [h0]; simp, by rw [h0]; simp, by rw [h0]; simp, by rw [h0]; simp⟩
  | i + 1, hi => by
    obtain ⟨h1, h2, h3, h4⟩ := after_sizes h (Nat.le_of_succ_le hi)
    have hs := claimsAfter_succ (a := a) hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hs]
    · simp only [(extendTable_getD _ _).1, h1, midF_length h, Nat.succ_mul]
    · simp only [scaled, Array.size_mapIdx, (extendTable_getD _ _).1, h2, laneF_length h, Nat.succ_mul]; rfl
    · simp only [addClaim]
      split
      · rw [List.length_mapIdx]; omega
      · rw [List.length_append]; simp only [List.length_singleton]; omega
    · simp only [addClaim]
      split
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
        have := h4 _ (List.getElem_mem hj)
        split
        · exact ⟨this.1, by simp only [List.length_append, List.length_singleton]; omega, this.2.2.1, this.2.2.2⟩
        · exact ⟨this.1, by omega, this.2.2⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · have := h4 p hp
          exact ⟨this.1, by omega, this.2.2⟩
        · rw [List.mem_singleton.mp hp]
          exact ⟨lowF_length h, by simp, rfl, rfl⟩

end

end ProverAsm.Whir.Open.Claims
