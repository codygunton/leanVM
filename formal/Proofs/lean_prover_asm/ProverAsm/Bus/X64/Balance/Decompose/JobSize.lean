module

public import ProverAsm.Bus.X64.Balance.Decompose.KJobsLoop
import ProverAsm.Bus.X64.Balance.Leaves.Reads

/-!
# `prove_balance`'s jobs: a job's column has `2 ^ κ` words

- `fw_sizes`: in an honest run the memory's four columns have the memory's size, the bytecode's counts the bytecode's.
- `sideJobs_size`: so the column of each job has `2 ^ κ` words: a job comes from a framework block, and its columns are as high as it.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance
open LeanVM LeanVM.Semantics LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

@[expose] public section

/-- **A column is as high as the log-size beside it says.** -/
def SizeOk (cols : Array (Array K)) (x : Nat × Nat) : Prop := (cols.getD x.1 #[]).size = 2 ^ x.2

/-- **The framework's columns in an honest run.** -/
theorem fw_sizes {L : Layout} {cols : Array (Array K)} (h : HonestBus L cols) :
    (∀ i < 4, SizeOk cols (i, L.logMemory)) ∧ SizeOk cols (4, L.logBytecode) := by
  obtain ⟨-, h, -⟩ := ProverAsm.Bus.X64.Balance.Leaves.honest_sizes h
  refine ⟨fun i hi ↦ (h i (by omega)).trans (congrArg (2 ^ ·) ?_), (h 4 (by decide)).trans (congrArg (2 ^ ·) rfl)⟩
  interval_cases i <;> rfl

/-- **A framework block's columns are as high as the block.** -/
theorem fw_size {a : BalanceArgs} (h : HonestBus a.L a.colsA) {s b : Nat} (hs : s < 2) (hb3 : b < 3) (hb : b < (sideBlks a s).length) :
    ∀ c ∈ ((sideBlks a s)[b]'hb).coords, ∀ i, (c = .col i ∨ ∃ k, c = .scaled i k) → SizeOk a.colsA (i, ((sideBlks a s)[b]'hb).kappa) := by
  obtain ⟨h1, h2⟩ := fw_sizes h
  have m0 := h1 0 (by decide)
  have m1 := h1 1 (by decide)
  have m2 := h1 2 (by decide)
  have m3 := h1 3 (by decide)
  intro c hc i hi
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  all_goals
    interval_cases b <;>
    rcases hi with rfl | ⟨k, rfl⟩ <;>
    simp [sideBlks, push, pull, sidesOf, frameworkPush, frameworkPull, bytecodeBlock, Block.full, memory0, memory1,
      memory2, memoryFinalCounters, bytecodeFinalCounters] at hc ⊢ <;>
    first | (subst hc; assumption) | (rcases hc with rfl | rfl | rfl <;> assumption) | (rcases hc with rfl | rfl | rfl | rfl <;> assumption)

/-- **The first `b` blocks' jobs** have columns of their sizes. -/
theorem blocksRun_size {a : BalanceArgs} (h : HonestBus a.L a.colsA) {r : List E × E × List E} {s : Nat} {cs0 : List ColumnClaim} (hs : s < 3) :
    ∀ b ≤ (sideBlks a s).length, ∀ x ∈ (blocksRun a r s cs0 b).2, SizeOk a.colsA x
  | 0, _ => by simp [blocksRun]
  | b + 1, hb => by
    rw [blocksRun_succ (by omega)]
    unfold decomposeStep
    split
    · exact blocksRun_size h hs b (by omega)
    · rename_i hn
      obtain ⟨hs2, hb3⟩ := owner_none_fw hs (by omega) hn
      exact foldl_coordJob _ _ (blocksRun_size h hs b (by omega)) fun c hc i hi => fw_size h hs2 hb3 (by omega) c hc i hi

/-- **A job's column has `2 ^ κ` words.** -/
theorem sideJobs_size {a : BalanceArgs} (h : HonestBus a.L a.colsA) {r : List E × E × List E} {s : Nat} {cs0 : List ColumnClaim} (hs : s < 3)
    {x : Nat × Nat} (hx : x ∈ sideJobs a r s cs0) : SizeOk a.colsA x :=
  blocksRun_size h hs _ (Nat.le_refl _) x hx

end

#guard_axioms sideJobs_size

end ProverAsm.Bus.X64.Balance.Decompose
