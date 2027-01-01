module

public import ProverX64V3Clmul.Pool.Leaves.CopyP

/-!
# `build_leaves`' trampoline: the bytes that a copy writes are its task's

`dst_task`: a byte of copy `l`'s destination is one that the task writes (`taskW`), since a slot once written stays written, and every slot of a copied part is written
(`written_B`). So a claim's copies write its own tasks' bytes only.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Bus.Leaves
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit
open ProverAsm.Witness.X64.Tramp (toNat_add_ofNat_of)

public section

/-- A written part keeps each slot that was written, and writes its own. -/
theorem writeAt_some {d src : Array (Option E)} {pos p : Nat} (hw : Written src src.size) (h : (∃ v, d[p]? = some (some v)) ∨ (pos ≤ p ∧ p < pos + src.size ∧ p < d.size)) :
    ∃ v, (writeAt d pos src)[p]? = some (some v) := by
  have hp : p < d.size := h.elim (fun ⟨v, hv⟩ ↦ (Array.getElem?_eq_some_iff.mp hv).1) (·.2.2)
  rw [getElem?_writeAt, Array.getElem?_eq_getElem hp, Option.map_some]
  by_cases hin : pos ≤ p ∧ p < pos + src.size
  · rw [ite_t hin]
    obtain ⟨v, hv⟩ := hw (p - pos) (by omega)
    exact ⟨v, by rw [getElem!_pos src (p - pos) (by omega), ← hv, Array.getElem?_eq_getElem]⟩
  · rw [ite_f hin, ← Array.getElem?_eq_getElem hp]
    exact h.resolve_right fun h ↦ hin ⟨h.1, h.2.1⟩

variable {y : LeavesJob} {t ci j : Nat}

theorem size_cPart {l : Nat} (hl : l < 3) : (cPart y t ci j l).size = lenOf y t / 4 ^ l := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · rw [cPart, size_lvsB, pow_zero, Nat.div_one]
  · rw [cPart, size_f4B, pow_one]
  · exact size_f16B

theorem written_cPart (hf : LeavesFilled y) (hj : j < (grpOf y t).length) {l : Nat} (hl : l < 3) : Written (cPart y t ci j l) (cPart y t ci j l).size := by
  obtain ⟨h1, h2, h3⟩ := written_B (ci := ci) hf hj
  rw [size_cPart hl]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · rw [pow_zero, Nat.div_one]; exact h1
  · rw [pow_one]; exact h2
  · exact h3

/-- **A level after a block**: the block's part written into its side. -/
theorem stB_succ_level (hj : j < (grpOf y t).length) {l : Nat} (hl : l < 3) (s : Nat) :
    (stB y t ci (j + 1)).1.get l s =
      if s = (blkOf y t j).side then writeAt ((stB y t ci j).1.get l s) (cPos y t ci j l) (cPart y t ci j l) else (stB y t ci j).1.get l s := by
  rw [stB_succ' hj]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> by_cases h : s = (blkOf y t j).side
  all_goals first
    | subst h; simp [lv2B, lv1B, Levels.get, cPos, cPart]
    | simp [lv2B, lv1B, Levels.get, h]

/-- Slot `p` of level `l` of side `s` is written. -/
@[expose] def Has (lv : Levels) (l s p : Nat) : Prop := ∃ v, (lv.get l s)[p]? = some (some v)

theorem Has.block (hf : LeavesFilled y) {l s p : Nat} (hl : l < 3) {j' : Nat} (hjj : j ≤ j') (hj' : j' ≤ (grpOf y t).length)
    (h : Has (stB y t ci j).1 l s p) : Has (stB y t ci j').1 l s p := by
  induction j', hjj using Nat.le_induction with
  | base => exact h
  | succ j' _ ih =>
    have := ih (by omega)
    unfold Has
    rw [stB_succ_level (by omega) hl]
    split
    · exact writeAt_some (written_cPart hf (by omega) hl) (.inl this)
    · exact this

theorem Has.chunk (hf : LeavesFilled y) {l s p : Nat} (hl : l < 3) {ci' : Nat} (hc : ci ≤ ci') (hc' : ci' ≤ nchOf y t)
    (h : Has (stC y t ci).1 l s p) : Has (stC y t ci').1 l s p := by
  induction ci', hc using Nat.le_induction with
  | base => exact h
  | succ ci' _ ih =>
    rw [stC_succ (by omega)]
    exact Has.block hf hl (Nat.zero_le _) (Nat.le_refl _) (by rw [stB_zero]; exact ih (by omega))

/-- **A slot of a copy's part is one that the task writes.** -/
theorem task_has (hf : LeavesFilled y) (hci : ci < nchOf y t) (hj : j < (grpOf y t).length) {l : Nat} (hl : l < 3)
    (hfit : cPos y t ci j l + lenOf y t / 4 ^ l ≤ y.levelLen l (blkOf y t j).side) {i : Nat} (hi : i < lenOf y t / 4 ^ l) :
    Has (taskLv y t) l (blkOf y t j).side (cPos y t ci j l + i) := by
  rw [taskLv_eq]
  refine Has.chunk hf hl (ci := ci + 1) hci (Nat.le_refl _) ?_
  rw [stC_succ hci]
  refine Has.block hf hl (j := j + 1) hj (Nat.le_refl _) ?_
  unfold Has
  rw [stB_succ_level hj hl, ite_t rfl]
  refine writeAt_some (written_cPart hf hj hl) (.inr ⟨Nat.le_add_right _ _, by rw [size_cPart hl]; omega, ?_⟩)
  rw [size_stB, size_noLevels y.lens hl]
  have hfit' : cPos y t ci j l + lenOf y t / 4 ^ l ≤ y.lens (blkOf y t j).side / 4 ^ l := hfit
  omega

/-- **A byte of a copy's destination is its task's.** -/
theorem dst_task (hf : LeavesFilled y) (hci : ci < nchOf y t) (hj : j < (grpOf y t).length) {l : Nat} (hl : l < 3) (hs : (blkOf y t j).side < 3)
    (hfit : cPos y t ci j l + lenOf y t / 4 ^ l ≤ y.levelLen l (blkOf y t j).side) (hnw : NoWrap (y.bases l (blkOf y t j).side) (24 * y.levelLen l (blkOf y t j).side))
    {i : Nat} (hi : i < cN y t l) : taskW y t (cDst y t ci j l + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  have hcN : i < 24 * (lenOf y t / 4 ^ l) := hi
  obtain ⟨v, hv⟩ := task_has hf hci hj hl hfit (i := i / 24) (by omega)
  refine ⟨l, hl, _, hs, ?_⟩
  have e : (cDst y t ci j l + BitVec.ofNat 64 i - y.bases l (blkOf y t j).side).toNat = 24 * cPos y t ci j l + i := by
    unfold cDst ProverAsm.Statement.Commit.off
    rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  unfold slotByte
  rw [e, ite_t (by rw [size_taskLv y t hl]; omega), show (24 * cPos y t ci j l + i) / 24 = cPos y t ci j l + i / 24 by omega, List.getD_eq_getElem?_getD,
    Array.getElem?_toList, hv]
  simp

end

end ProverX64V3Clmul.Pool.Leaves
