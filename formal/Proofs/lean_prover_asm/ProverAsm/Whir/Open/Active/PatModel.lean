module

public import ProverAsm.Whir.Open.Active.Find
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The patterns' active blocks: what the loop computes

`patTerms a j`: the terms where the first `j` patterns have their active blocks. `patTerms_zero`, `patList_succ`, `patTerms_all`: the loop's start, one turn and its end. `claimsOf_lt`: a pattern's claims are claims of the call.
-/

namespace ProverAsm.Whir.Open.Active

open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Model.Whir.StackOpen
open ProverAsm.Whir.Open.Claims (claimsAfter claimsAfter_zero claimsAfter_succ claimsAfter_all addClaim)
open LeanVM.Parameters

set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks claimsAfter

@[expose] public section

/-- Whether one of the claims `cs` has a factor on block `h`. -/
def anyOn (a : OpenArgs) (cs : List Nat) (h : Nat) : Bool := cs.any fun c ↦ nonzero a c h

/-- The blocks where one of the claims `cs` has a factor. -/
def actOf (a : OpenArgs) (cs : List Nat) : Array Bool := Array.ofFn (n := blocks a) fun h ↦ anyOn a cs h.val

/-- The patterns, the first `j` with their active blocks. -/
def patList (a : OpenArgs) (j : Nat) : List Pattern := (openClaims a).2.2.mapIdx fun i p ↦ if i < j then { p with active := actOf a p.claims } else p

/-- The count of the patterns. -/
def patCount (a : OpenArgs) : Nat := (openClaims a).2.2.length

/-- The claims of pattern `j`. -/
def claimsOf (a : OpenArgs) (j : Nat) : List Nat := ((openClaims a).2.2[j]?.map (·.claims)).getD []

/-- **The terms with the active blocks of the first `j` patterns.** -/
def patTerms (a : OpenArgs) (j : Nat) : Model.Whir.StackOpen.Terms := { rangeTerms a a.rest.length with patterns := patList a j }

end

public section

variable {a : OpenArgs} {i j : Nat}

theorem patList_length (a : OpenArgs) (j : Nat) : (patList a j).length = patCount a := List.length_mapIdx

theorem patTerms_zero (a : OpenArgs) : patTerms a 0 = rangeTerms a a.rest.length := by
  have h : patList a 0 = (openClaims a).2.2 := by
    refine List.ext_getElem (patList_length a 0) fun i h1 h2 ↦ ?_
    simp only [patList, List.getElem_mapIdx, Nat.not_lt_zero, ite_false]
  unfold patTerms
  rw [h]
  rfl

theorem patList_claims (hj : j < (patList a i).length) : (patList a i)[j].claims = claimsOf a j := by
  have h1 : j < (openClaims a).2.2.length := Nat.lt_of_lt_of_eq hj (patList_length a i)
  unfold claimsOf
  rw [List.getElem?_eq_getElem h1]
  simp only [patList, List.getElem_mapIdx, Option.map_some, Option.getD_some]
  split <;> rfl

/-- **One turn**: pattern `j` gets its active blocks. -/
theorem patList_succ (hj : j < (patList a j).length) : patList a (j + 1) = (patList a j).set j { (patList a j)[j] with active := actOf a (claimsOf a j) } := by
  refine List.ext_getElem (by rw [List.length_set, patList_length, patList_length]) fun i h1 h2 ↦ ?_
  rw [List.getElem_set]
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, ← patList_claims hj]
    simp only [patList, List.getElem_mapIdx, Nat.lt_succ_self, Nat.lt_irrefl, ite_true, ite_false]
  · rw [ite_eq_right h]
    simp only [patList, List.getElem_mapIdx]
    by_cases hi : i < j
    · rw [ite_eq_left hi, ite_eq_left (Nat.lt_succ_of_lt hi)]
    · rw [ite_eq_right hi, ite_eq_right (by omega)]

theorem patTerms_succ (hj : j < (patTerms a j).patterns.length) : { patTerms a j with patterns := (patTerms a j).patterns.set j { (patTerms a j).patterns[j] with active := actOf a (claimsOf a j) } } = patTerms a (j + 1) := by
  unfold patTerms
  rw [patList_succ hj]

/-- **The end**: the terms of the cut at 3172. -/
theorem patTerms_all (h : 16 ≤ a.μ) : patTerms a (patCount a) = activeTerms a := by
  have hl : min (openLane a) lowVarsMax = lowVarsMax := Nat.min_eq_right (by unfold openLane lowVarsMax; omega)
  have hp : (openPoints a).length = a.rest.length := by rw [openPoints, List.length_map]
  have hc : ((List.zip (openPoints a) ((openPowers a).drop 1)).zipIdx).foldl (claimStep a.μ (openLane a) lowVarsMax) (#[], #[], []) = openClaims a := by
    unfold openClaims
    rfl
  have hm : patList a (patCount a) = (openClaims a).2.2.map fun p ↦ { p with active := actOf a p.claims } := by
    refine List.ext_getElem (by rw [patList_length, List.length_map]; rfl) fun i h1 h2 ↦ ?_
    simp only [patList, List.getElem_mapIdx, List.getElem_map]
    exact ite_eq_left (Nat.lt_of_lt_of_eq h1 (patList_length a (patCount a)))
  unfold patTerms activeTerms openBasis initialBasis
  simp only [hl, hp, hc, hm, ite_true]
  refine Terms.mk.injEq .. ▸ ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  have hb : 2 ^ (openLane a - min (openLane a) lowVarsMax) = blocks a := by rw [hl]; rfl
  have ofFn : ∀ {n n' : Nat} (f : Nat → Bool), n = n' → Array.ofFn (n := n) (fun h ↦ f h.val) = Array.ofFn (n := n') fun h ↦ f h.val := fun f h ↦ by subst h; rfl
  refine List.map_congr_left fun p _ ↦ ?_
  exact congrArg (fun act ↦ ({ p with active := act } : Pattern)) (ofFn (anyOn a p.claims) hb.symm)

/-- The claims of the patterns after `i` claims are before `i`. -/
theorem after_claims : ∀ {i : Nat}, i ≤ a.rest.length → ∀ p ∈ (claimsAfter a i).2.2, ∀ c ∈ p.claims, c < i
  | 0, _, p, hp, _, _ => by
    rw [claimsAfter_zero] at hp
    exact absurd hp List.not_mem_nil
  | i + 1, hi, p, hp, c, hc => by
    have ih := after_claims (Nat.le_of_succ_le hi)
    rw [claimsAfter_succ hi] at hp
    simp only [addClaim] at hp
    split at hp
    · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
      have h1 := ih _ (List.getElem_mem hj)
      split at hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact Nat.lt_succ_of_lt (h1 c hc)
        · rw [List.mem_singleton.mp hc]
          exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h1 c hc)
    · rcases List.mem_append.mp hp with hp | hp
      · exact Nat.lt_succ_of_lt (ih p hp c hc)
      · rw [List.mem_singleton.mp hp] at hc
        rw [List.mem_singleton.mp hc]
        exact Nat.lt_succ_self _

theorem claimsOf_lt {c : Nat} (hc : c ∈ claimsOf a j) : c < a.rest.length := by
  unfold claimsOf at hc
  cases h : (openClaims a).2.2[j]? with
  | none => rw [h] at hc; exact absurd hc List.not_mem_nil
  | some p =>
    rw [h] at hc
    have hp := List.mem_of_getElem? h
    rw [← claimsAfter_all] at hp
    exact after_claims (Nat.le_refl _) p hp c hc

end

#guard_axioms patTerms_all
#guard_axioms claimsOf_lt

end ProverAsm.Whir.Open.Active
