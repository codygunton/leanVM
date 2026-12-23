module

public import ProverAsm.Layout.X64.Build.S4Bufs

/-!
# The small memory's fill in memory

`fillMemorySmall` writes each cell's four values through the memory's four windows (`writeCell`). `bufsAt_writeCell`:
the buffers hold `writeCell`'s after a step that writes the cell's four slots (`hnew`) and keeps every other written
slot (`hold`). `memPre i` is the buffers after the first `i` cells, `fillMemorySmall`'s at the memory's length.
-/

namespace ProverAsm.Layout.X64.Build

open ProverAsm.Model.Witness.Columns (Buf Win Bufs Cell cellValues writeCell fillMemorySmall fold_inv gPowers)
open ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open LeanVM.Parameters (K)

@[expose] public section

/-- **The buffers after a cell's four writes**: each of the cell's slots in bounds holds its value (`hnew`), every
other written slot keeps its word (`hold`). -/
theorem bufsAt_writeCell {d d' : DataMem} {ba : BufAddrs} {b : Bufs} {wins : Array Win} {gpow : Array K}
    {page : Option (Array Cell)} {i : Nat} (hb : BufsAt d ba b)
    (hnew : ∀ c (hc : c < 4), (wins.getD c Win.empty).off + i < b.len (wins.getD c Win.empty).buf →
      KsAt d' (off (ba.at (wins.getD c Win.empty).buf) (8 * ((wins.getD c Win.empty).off + i)))
        [(cellValues gpow page i)[c]])
    (hold : ∀ buf j v, b.get buf j = some v →
      (∀ c < 4, ¬ (buf = (wins.getD c Win.empty).buf ∧ j = (wins.getD c Win.empty).off + i)) →
      KsAt d (off (ba.at buf) (8 * j)) [v] → KsAt d' (off (ba.at buf) (8 * j)) [v]) :
    BufsAt d' ba (writeCell b wins gpow page i) := by
  refine bufsAt_iff.2 ?_
  unfold writeCell
  have key := fold_inv (fun k (b' : Bufs) => (∀ buf, b'.len buf = b.len buf) ∧ ∀ buf j v, b'.get buf j = some v →
      (∀ c, k ≤ c → c < 4 → ¬ (buf = (wins.getD c Win.empty).buf ∧ j = (wins.getD c Win.empty).off + i)) →
      KsAt d' (off (ba.at buf) (8 * j)) [v]) 4
    (fun c hc b => b.write (wins.getD c Win.empty) i (cellValues gpow page i)[c]) b
    ⟨fun _ => rfl, fun buf j v h hn => hold buf j v h (fun c hc => hn c (Nat.zero_le _) hc)
      (bufsAt_iff.1 hb buf j v h)⟩
    (fun k hk a ⟨hl, ha⟩ => ⟨fun buf => (Bufs.len_write _ _ _ _ buf).trans (hl buf), fun buf j v h hn => by
      rw [Bufs.get_write] at h
      split_ifs at h with hw
      · cases h
        obtain ⟨rfl, rfl, hj⟩ := hw
        exact hnew k hk (by rw [← hl]; exact hj)
      · refine ha buf j v h fun c h1 h2 => ?_
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact fun ⟨e1, e2⟩ => hw ⟨e1, e2, get_lt h⟩
        · exact hn c h1 h2⟩)
  exact fun buf j v h => key.2 buf j v h fun c h1 h2 => absurd h2 (by omega)

/-- The buffers' lengths after a cell's writes. -/
theorem len_writeCell (b : Bufs) (wins : Array Win) (gpow : Array K) (page : Option (Array Cell)) (i : Nat)
    (buf : Buf) : (writeCell b wins gpow page i).len buf = b.len buf := by
  unfold writeCell
  exact fold_inv (fun _ (b' : Bufs) => b'.len buf = b.len buf) 4 _ b rfl
    fun _ _ a ha => (Bufs.len_write _ _ _ _ buf).trans ha

/-- **The small fill's buffers after `i` cells**, from `b`, page `0` of the memory read. -/
def memPre (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory) (i : Nat) :
    Bufs :=
  Nat.fold i (fun j _ b ↦ writeCell b wins gpow (mem.page 0) j) b

theorem memPre_zero (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory) :
    memPre b wins gpow mem 0 = b := by
  simp [memPre]

theorem memPre_succ (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory)
    (i : Nat) : memPre b wins gpow mem (i + 1) = writeCell (memPre b wins gpow mem i) wins gpow (mem.page 0) i := by
  unfold memPre
  rw [Nat.fold_succ]

theorem memPre_len (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory) :
    memPre b wins gpow mem mem.len = fillMemorySmall b wins gpow mem := rfl

theorem len_memPre (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory)
    (i : Nat) (buf : Buf) : (memPre b wins gpow mem i).len buf = b.len buf := by
  induction i with
  | zero => rw [memPre_zero]
  | succ i ih => rw [memPre_succ, len_writeCell, ih]

end

end ProverAsm.Layout.X64.Build
