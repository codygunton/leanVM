module

public import ProverAsm.Whir.Rec.Zero.States
import ProverAsm.Model.Whir.StackOpen.Weight
import ProverAsm.Model.Whir.Induce.LanesEquiv
import ProverAsm.Model.Whir.StackOpen.OpenEq
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Model.Whir.StackOpen.LiftEq
import ProverAsm.Heavy

/-!
# The sizes of the lanes' tables and of the basis

`ZeroSizes`: the numbers of the stretch from the lanes' rounds to the folded polynomial, from the entry (`zero_sizes`): a lane's index has `μ - 6` bits, at least 10 and at most 24; the last row of `A` has one entry for each
term; the six challenges.
-/

namespace ProverAsm.Whir.Rec.Zero

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Whir
open ProverAsm.Model.Whir.Induce (LaneRounds foldRows size_foldRows)
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.Whir.StackOpen (degreeE)

public section

variable {π : KeccakState → KeccakState}

/-- After `j` of `k` rounds the rows of `A` are `2 ^ (k - j)`, and there are `j` challenges. -/
theorem laneIter_sizes {x : LaneRounds × ProverState} {k n : Nat} (hn : 0 < n) (h1 : x.1.nTerms = n) (h2 : x.1.a.size = 2 ^ k * n) : ∀ j ≤ k,
    (laneIter π x j).1.nTerms = n ∧ (laneIter π x j).1.a.size = 2 ^ (k - j) * n ∧ (laneIter π x j).1.rs.length = x.1.rs.length + j ∧ (laneIter π x j).1.stack = x.1.stack
  | 0, _ => ⟨h1, h2, rfl, rfl⟩
  | j + 1, hj => by
    obtain ⟨a1, a2, a3, a4⟩ := laneIter_sizes hn h1 h2 j (by omega)
    refine ⟨a1, ?_, ?_, a4⟩
    · show (foldRows (laneIter π x j).1.a (laneIter π x j).1.nTerms _).size = _
      rw [size_foldRows, a1, a2, show k - j = k - (j + 1) + 1 by omega, Nat.pow_succ]
      have e : ∀ q, (q * 2 * n + 2 * n - 1) / (2 * n) = q := fun q ↦ by
        rw [Nat.mul_assoc]
        generalize hm : q * (2 * n) = m
        rw [show m + 2 * n - 1 = (2 * n - 1) + m by omega, ← hm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [e]
    · show ((laneIter π x j).1.rs ++ [_]).length = _
      rw [List.length_append, a3]
      rfl

/-- The lifted weight has an element for each word of a lane. -/
theorem size_lift (T : ProverAsm.Model.Whir.StackOpen.Terms) (y : Array E) (h : T.lowVars ≤ T.laneVars) : (T.lift y).size = 2 ^ T.laneVars := by
  refine (ProverAsm.Model.Whir.StackOpen.flatMap_range_getD (2 ^ T.lowVars) _ (fun l ↦ (ProverAsm.Model.Whir.StackOpen.foldl_addRing _ l _ _ (by rw [Array.size_ofFn])).1) T.nBlocks).1.trans ?_
  rw [ProverAsm.Model.Whir.StackOpen.Terms.nBlocks, ← Nat.pow_add, Nat.sub_add_cancel h]

theorem ladder_low : ∀ μ < 31, ∀ ρ < 5, (Whir.ladder μ ρ).isSome = true → 16 ≤ μ := by decide +kernel

/-- **The sizes.** -/
structure ZeroSizes (a : RecArgs) (threads : Nat) : Prop where
  mu : 10 ≤ a.laneVars ∧ a.laneVars ≤ 24 ∧ a.μ = a.laneVars + 6
  terms : a.B.terms.laneVars = a.laneVars ∧ 192 ≤ a.nTerms
  row : (lastRow a threads).size = a.nTerms
  rs : (lanesAfter keccakF1600 a threads 6).1.rs.length = 6
  sizeA : a.B.a.size = 64 * a.nTerms

theorem zero_sizes [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (threads : Nat) : ZeroSizes a threads := by
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  obtain ⟨m1, -, m2⟩ := ProverAsm.Model.Whir.Recursive.ladder_range hl
  have m3 := ladder_low _ m1 _ m2 (by rw [hl]; rfl)
  obtain ⟨layout, point, rest, ⟨lambdas, weights, hB, hlam, hw, -⟩, -⟩ := hE.basis
  obtain ⟨s1, s2, s3⟩ := ProverAsm.Model.Whir.StackOpen.initialBasis_shape a.stack.toArray a.μ (a.μ - 6) (rest.map (ProverAsm.Model.Whir.StackOpen.toPoint a.μ)) lambdas (ProverAsm.Model.Whir.StackOpen.ringOffset a.μ layout) weights (Nat.sub_le _ _)
    (by rw [hlam, List.length_map])
  rw [← hB] at s1 s2 s3
  have hn : a.nTerms = a.B.terms.nTerms := rfl
  have hv : a.laneVars = a.μ - 6 := rfl
  have h192 : 192 ≤ a.nTerms := by
    have : 0 < weights.length := List.length_pos_iff.mpr hw
    rw [hn, s2]
    show 192 ≤ _ + 192 * weights.length
    omega
  have hA : a.B.a.size = 64 * a.nTerms := by
    rw [s3, hn, s2, show a.μ - (a.μ - 6) = 6 by omega]
    exact congrArg (· * _) (by decide : (2 ^ 6 : Nat) = 64)
  obtain ⟨-, r2, r3, -⟩ := laneIter_sizes (π := keccakF1600) (x := laneStart a (a.B.terms.project threads a.stack.toArray)) (k := 6) (n := a.nTerms) (by omega) rfl hA 6 (Nat.le_refl _)
  exact ⟨⟨by omega, by omega, by omega⟩, ⟨s1, h192⟩, r2.trans (Nat.one_mul _), r3, hA⟩

end

#guard_axioms zero_sizes

end ProverAsm.Whir.Rec.Zero
