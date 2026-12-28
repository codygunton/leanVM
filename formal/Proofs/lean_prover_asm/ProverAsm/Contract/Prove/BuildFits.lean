module

public import ProverAsm.Contract.Prove.CommitSizes
public import ProverAsm.Model.Witness.Columns.Equiv
import ProverAsm.Heavy

/-!
# The sizes that `layout::build` allocates do not overflow

The code of `cpu::prove_execution` from 118 to 2656 computes four sizes of vectors of 8-byte words. Each has a branch
to a capacity overflow, taken when the size has more than `2 ^ 63 - 8` bytes:

- 167 to 176: the powers `g^i`, as many words as the largest of the memory's length, its used part and the program's
  length;
- 348 to 358: the committed stack, `n_lanes` blocks of `2 ^ (mu - 6)` words;
- 571 to 585 and 616 to 624: a column of the reduction's steps, `2 ^ n_log` words.

`build_logs` bounds the logarithms by the stack's, and `build_fits` gives the bytes when the stack has at most `2 ^ 30`
words, which the layout's check asks (`Whir.maxLogStack`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.Witness.Columns
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier

public section

variable {bytecode : List K} {κ : Nat} {acc : Rows} {L : Layout}

/-- A column with a block of its own is no longer than the stack. -/
theorem column_le (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L) {c : Nat}
    (hc : c ∈ blockColsOf (kappasOf L)) : (kappasOf L).getD c 0 ≤ L.stackLog := by
  obtain ⟨-, -, -, -, -, -, -, hP, -⟩ := layout_facts hL
  have h1 : 2 ^ (kappasOf L).getD c 0 ≤ placedTotal (kappasOf L) :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hc)
  exact (Nat.pow_le_pow_iff_right (by decide)).mp (h1.trans hP)

/-- **The memory's, the program's and the steps' logarithms** are at most the stack's. -/
theorem build_logs (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L) :
    κ ≤ L.stackLog ∧ L.logBytecode ≤ L.stackLog ∧ nStepsLog (acc.tabs.getD 5 #[]).size + 6 ≤ L.stackLog := by
  obtain ⟨h1, -, -, h4, -⟩ := layout_facts hL
  have hm : ∀ c, c < 6 → c ∈ blockColsOf (kappasOf L) := fun c hc =>
    (mem_blockColsOf_layout L c).mpr ⟨by omega, by omega, by omega⟩
  have k0 : (kappasOf L).getD 0 0 = L.logMemory := kappasOf_getD L (by decide)
  have k4 : (kappasOf L).getD 4 0 = L.logBytecode := kappasOf_getD L (by decide)
  have k5 : (kappasOf L).getD 5 0 = keccakLog L + 6 := kappasOf_getD L (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, ← k0]
    exact column_le hL (hm 0 (by decide))
  · rw [← k4]
    exact column_le hL (hm 4 (by decide))
  · rw [← h4, ← k5]
    exact column_le hL (hm 5 (by decide))

/-- **The bytes that the build allocates**, for a stack of at most `2 ^ 30` words. -/
theorem build_fits (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmu : L.stackLog ≤ Whir.maxLogStack) :
    (∀ n, n ≤ 2 ^ κ ∨ n ≤ 2 ^ L.logBytecode → 8 * n ≤ 2 ^ 63 - 8) ∧
      8 * (L.stackLanes * 2 ^ (L.stackLog - 6)) ≤ 2 ^ 63 - 8 ∧
      8 * 2 ^ nStepsLog (acc.tabs.getD 5 #[]).size ≤ 2 ^ 63 - 8 := by
  have hmu : L.stackLog ≤ 30 := hmu
  obtain ⟨h1, h2, h3⟩ := build_logs hL
  obtain ⟨-, -, h64⟩ := stack_bounds hL
  have hp : ∀ {k}, k ≤ 30 → 2 ^ k ≤ 2 ^ 30 := fun h => Nat.pow_le_pow_right (by decide) h
  have e1 := hp (h1.trans hmu)
  have e2 := hp (h2.trans hmu)
  have e3 := hp (show nStepsLog (acc.tabs.getD 5 #[]).size ≤ 30 by omega)
  have e4 := Nat.mul_le_mul h64 (hp (show L.stackLog - 6 ≤ 30 by omega))
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · rcases hn with hn | hn <;> omega
  · omega
  · omega

end

#guard_axioms build_logs
#guard_axioms build_fits

end ProverAsm.Contract.Prove.EntryImage
