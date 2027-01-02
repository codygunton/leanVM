module

public import ProverAsm.Whir.Rec.Commit.SumAll
import ProverAsm.Model.Whir.Induce.LanesEquiv

/-!
# The out-of-domain value's sum: the value (x86-64)

- `chunks_sum`: the sums of all chunks of 2048 rows add up to the sum over the rows.
- `slots_ood`: so the slots' values add up to the level's out-of-domain value.
-/

namespace ProverAsm.Whir.Rec.Commit

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Whir NativeRustcX64
open ProverAsm.Whir.X64.RecDrain (OptEAt dotChunk chunkLo chunkHi roundChunk)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)

public section

/-- A chunk's sum, over its rows. -/
theorem foldl_rows (f : Nat → E) (s : Nat) : ∀ (l : Nat) (x : E), (List.range' s l).foldl (fun a i ↦ a + f i) x = x + ∑ i ∈ Finset.range l, f (s + i)
  | 0, x => by simp
  | l + 1, x => by rw [List.range'_concat, List.foldl_append, foldl_rows f s l x, Finset.sum_range_succ, Nat.one_mul, ← add_assoc]; rfl

theorem chunks_sum (p eq : List E) : ∀ m, ((List.range m).map (dotChunk p eq)).sum = ∑ i ∈ Finset.range (min p.length (2048 * m)), p.getD i 0 * eq.getD i 0
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, chunks_sum p eq m, List.map_singleton, List.sum_singleton]
    unfold dotChunk
    rw [foldl_rows (fun i ↦ p.getD i 0 * eq.getD i 0), zero_add]
    show _ + ∑ i ∈ Finset.range (min p.length (2048 * (m + 1)) - 2048 * m), p.getD (2048 * m + i) 0 * eq.getD (2048 * m + i) 0 = _
    by_cases h : p.length ≤ 2048 * m
    · rw [show min p.length (2048 * (m + 1)) - 2048 * m = 0 by omega, show min p.length (2048 * m) = p.length by omega, show min p.length (2048 * (m + 1)) = p.length by omega]
      simp
    · obtain ⟨r, hr⟩ : ∃ r, min p.length (2048 * (m + 1)) = 2048 * m + r := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
      rw [hr, show min p.length (2048 * m) = 2048 * m by omega, Nat.add_sub_cancel_left, Finset.sum_range_add]

theorem optSum_eq (vs : Nat → Option E) : ∀ n, optSum vs n = ∑ w ∈ Finset.range n, (vs w).getD 0
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, ← optSum_eq vs n]; rfl

/-- **The slots' values add up to the level's out-of-domain value.** -/
theorem slots_ood {T : Nat} {buf : BitVec 64} {s : LevelState} {z : List E} {d : DataMem} (h : SlotsSum T buf s.p.toList (eqTable z).toList d) (hsz : s.p.size = (eqTable z).size) :
    ∃ vs : Nat → Option E, (∀ w < T, OptEAt d (off buf (128 * w)) (vs w)) ∧ optSum vs T = oodSent s z := by
  obtain ⟨vs, h1, h2⟩ := h
  refine ⟨vs, h1, ?_⟩
  rw [optSum_eq, h2, chunks_sum]
  unfold oodSent dotA
  rw [ProverAsm.Model.Whir.Induce.sumRange_eq, ← hsz, Nat.min_self, show min s.p.toList.length (2048 * ((s.p.toList.length + 2048 - 1) / 2048)) = s.p.size by rw [Array.length_toList]; omega]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end

#guard_axioms slots_ood

end ProverAsm.Whir.Rec.Commit
