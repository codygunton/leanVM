module

public import ProverAsm.Contract.Whir.OpenTerms
public import ProverAsm.Contract.Whir.RecEntry
import ProverAsm.Model.Whir.StackOpen.Build
import ProverAsm.Model.Whir.StackOpen.Table
import ProverAsm.Whir.Open.Target.Front
import ProverAsm.Heavy

/-!
# The sizes of the opening's basis

`shape_of`: the basis that the opening builds has the sizes that the recursive prover's jobs ask for (`RecShape`), if there is a claim besides the ring's and the ring claim's point has at least ten coordinates. `OpenPre` says neither:
both are facts of the caller's layout and claims.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 Kraken.X64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Model.Whir.StackOpen
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

public section

/-- One claim adds at most one pattern. -/
theorem claimStep_patterns (logN laneVars lowVars : Nat) (st : ClaimsState) (cl : (PointClaim × E) × Nat) : (claimStep logN laneVars lowVars st cl).2.2.length ≤ st.2.2.length + 1 := by
  obtain ⟨g, l, p⟩ := st
  obtain ⟨⟨c, x⟩, i⟩ := cl
  simp only [claimStep]
  split
  · rw [List.length_mapIdx]
    exact Nat.le_succ _
  · rw [List.length_append]
    exact Nat.le_refl _

theorem foldl_patterns (logN laneVars lowVars : Nat) : ∀ (cs : List ((PointClaim × E) × Nat)) (st : ClaimsState), (cs.foldl (claimStep logN laneVars lowVars) st).2.2.length ≤ st.2.2.length + cs.length
  | [], _ => Nat.le_refl _
  | c :: cs, st => by
    have h1 := foldl_patterns logN laneVars lowVars cs (claimStep logN laneVars lowVars st c)
    have h2 := claimStep_patterns logN laneVars lowVars st c
    rw [List.foldl_cons, List.length_cons]
    omega

/-- Every pattern has a claim. -/
theorem foldl_claims (logN laneVars lowVars : Nat) : ∀ (cs : List ((PointClaim × E) × Nat)) (st : ClaimsState), (∀ p ∈ st.2.2, p.claims ≠ []) → ∀ p ∈ (cs.foldl (claimStep logN laneVars lowVars) st).2.2, p.claims ≠ []
  | [], _, h => h
  | c :: cs, st, h => foldl_claims logN laneVars lowVars cs _ fun p hp ↦ by
    obtain ⟨g, l, ps⟩ := st
    obtain ⟨⟨pc, x⟩, i⟩ := c
    simp only [claimStep] at hp
    split at hp
    · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
      split
      · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      · exact h _ (List.getElem_mem _)
    · rcases List.mem_append.mp hp with hp | hp
      · exact h p hp
      · rw [List.mem_singleton.mp hp]
        exact List.cons_ne_nil _ _

variable {a : OpenArgs}

/-- The scales of the claims besides the ring's are as many as the claims. -/
theorem scales_length (a : OpenArgs) : ((openPowers a).drop 1).length = a.rest.length := by
  rw [List.length_drop, powers_len]
  rfl

/-- **The basis's sizes**, for a stack of at least `2 ^ 16` and at most `2 ^ 30` words and at least one claim besides the ring's. -/
theorem terms_shape (h16 : 16 ≤ a.μ) (h30 : a.μ ≤ 30) (h1 : 0 < a.rest.length) (hn : a.rest.length + 1 ≤ maxStackedClaims) : TermsShape a.μ (openBasis a).terms := by
  have hlow : min (openLane a) lowVarsMax = 10 := by
    unfold openLane lowVarsMax
    omega
  have hls := scales_length a
  have hfl : (List.zip (openPoints a) ((openPowers a).drop 1)).length = a.rest.length := by rw [List.length_zip, hls, openPoints, List.length_map, Nat.min_self]
  have hlane : openLane a ≤ a.μ := Nat.sub_le _ _
  have hll : 10 ≤ openLane a := by
    unfold openLane
    omega
  have hC := claimsLoop a.μ (openLane a) 10 (List.zip (openPoints a) ((openPowers a).drop 1)) hll hlane
  have hpl := foldl_patterns a.μ (openLane a) 10 (List.zip (openPoints a) ((openPowers a).drop 1)).zipIdx (#[], #[], [])
  rw [List.length_zipIdx, hfl] at hpl
  have hne := foldl_claims a.μ (openLane a) 10 (List.zip (openPoints a) ((openPowers a).drop 1)).zipIdx (#[], #[], []) fun _ h ↦ absurd h List.not_mem_nil
  rw [hfl] at hC
  have hlp : (openPoints a).length = a.rest.length := List.length_map _
  have hnb : 2 ^ (openLane a - 10) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by unfold openLane; omega)
  have hbits := fun (pt : List E) (o : Nat) ↦ splitFactors_length 10 (openLane a) (pointFactors pt o a.μ) hll (by rw [length_pointFactors]; exact hlane)
  unfold openBasis initialBasis
  simp only [hlow]
  generalize hst : (List.zip (openPoints a) ((openPowers a).drop 1)).zipIdx.foldl (claimStep a.μ (openLane a) 10) (#[], #[], []) = st at hC hpl hne ⊢
  refine ⟨rfl, rfl, ?_, fun q hq ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, -⟩ := hC.covered 0 h1
    rw [List.length_map]
    exact List.length_pos_of_mem hp
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    refine ⟨?_, by rw [Array.size_ofFn, hlow]; rfl, fun c hc ↦ ?_⟩
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hne p hp)
      have h2 := (hC.pat_claims p hp c hc).2
      show p.low.size = 1024
      rw [hC.pat_low p hp, size_table, ← h2]
      unfold claimSplit
      rw [(hbits _ _).1]
      rfl
    · rw [List.length_map, List.length_range, hlp]
      exact (hC.pat_claims p hp c hc).1
  · show st.1.size = _
    rw [hC.gamma_size, List.length_map, List.length_range, hlp]
    rfl
  · refine ⟨_, rfl, ?_, ?_, ?_⟩
    · show (table _).size = 1024
      rw [size_table]
      exact congrArg (2 ^ ·) (hbits _ _).1
    · show (table _).size = _
      rw [size_table]
      exact congrArg (2 ^ ·) (hbits _ _).2.1
    · show (openPoints a).length + degreeE * 0 = _
      rw [List.length_map, List.length_range]
      rfl
  · show 2 ^ (openLane a - 10) * _ < _
    rw [List.length_map]
    have h4 : st.2.2.length ≤ maxStackedClaims := by
      have hp' : st.2.2.length ≤ 0 + a.rest.length := hpl
      omega
    calc _ ≤ 2 ^ 14 * maxStackedClaims := Nat.mul_le_mul hnb h4
      _ < _ := by decide
  · rw [List.length_map, List.length_range, hlp]
    exact Nat.lt_of_le_of_lt (Nat.le_of_succ_le hn) (by decide)

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {m0 : MachineData}

/-- The stack's variables are 16 to 30. -/
theorem mu_range (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : 16 ≤ a.μ ∧ a.μ ≤ 30 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hE
  unfold Whir.ladder at h
  split at h
  next ha => exact ⟨ha.1, ha.2.1⟩
  next => cases h

/-- The ring claim's point has `q_keccak`'s variables. -/
theorem point_vars (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : a.point.length = (a.layout.placement qkeccak).variableCount := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hE
  exact h

/-- **The shape that the recursive prover's jobs need**, for a call of it on the opening's basis. `h1` and `h10` are the caller's: there is a claim besides the ring's, and `q_keccak` has at least ten variables. -/
theorem shape_of (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h1 : 0 < a.rest.length) (h10 : 10 ≤ (a.layout.placement qkeccak).variableCount)
    {r : RecArgs} (hμ : r.μ = a.μ) (hs : r.stack = a.stack) (hB : r.B = openBasis a) : RecShape r := by
  have b3 := point_vars hE
  obtain ⟨b1, b2⟩ := mu_range hE
  unfold RecShape
  rw [hμ, hs, hB]
  refine ⟨terms_shape b1 b2 h1 hn, a.layout, a.point, a.rest, ⟨(openPowers a).drop 1, [openRing a], rfl, scales_length a, List.cons_ne_nil _ _, fun w hw ↦ by rw [List.mem_singleton.mp hw]; rfl⟩, by omega, ?_⟩
  rw [b3]
  exact blockOff_dvd _ _ _

end

/-- **A layout that the verifier builds gives `q_keccak` at least ten variables.** -/
theorem keccak_ten {bytecode : List K} {logMemory : Nat} {rows : List Nat} {l : Layout} (h : buildLayout bytecode logMemory rows = some l) : 10 ≤ (l.placement qkeccak).variableCount := by
  unfold buildLayout at h
  split at h
  · cases h
  split_ifs at h with hc
  obtain ⟨-, -, -, -, -, hlen⟩ := hc
  rw [← Option.some.inj h]
  generalize hT : List.zipWith (fun rows floor ↦ max (LeanVM.log2Ceil rows) floor) rows tableLogFloors = hs
  have hk : 9 ≤ hs.getD opKeccak 0 := by
    have h5 : opKeccak < rows.length := by rw [hlen]; decide
    have h6 : opKeccak < tableLogFloors.length := by decide
    rw [← hT, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_zipWith]; omega), List.getElem_zipWith]
    exact Nat.le_trans (show 9 ≤ tableLogFloors[opKeccak]'(by decide) by decide) (Nat.le_max_right _ _)
  have h7 : ∀ (k : List Nat) (q : Nat), k[5]? = some q → ∀ x, x = (placementsOf k).1 → ((x.getD qkeccak none).getD default).variableCount = q := by
    rintro k q hq _ rfl
    have h8 : keccakSlot 5 = none := by decide
    have h9 : 5 ∉ keccakVirtualColumns := by decide
    simp [placementsOf, List.getD_eq_getElem?_getD, qkeccak, hq, h8, h9]
  have h10 : ∀ lb, 10 ≤ (((placementsOf (columnKappas logMemory lb hs)).1.getD qkeccak none).getD default).variableCount := fun lb ↦
    Nat.le_trans (show 10 ≤ hs.getD opKeccak 0 + qkeccakSlotBits by rw [show qkeccakSlotBits = 6 by decide]; omega) (Nat.le_of_eq (h7 (columnKappas logMemory lb hs) _ rfl _ rfl).symm)
  exact h10 _

#guard_axioms shape_of
#guard_axioms keccak_ten

end

end ProverAsm.Whir.Open.Target
