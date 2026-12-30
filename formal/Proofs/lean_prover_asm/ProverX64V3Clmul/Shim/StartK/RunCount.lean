module

/-!
# `start`'s run of hints at one `pc`: the panic at `.LBB19_88` is dead

Phase F counts the records at the first one's `pc` (`.LBB19_83` to `.LBB19_87`, the run `runLen`):
RBP `j` the records matched, RDX `88 j`, RCX `88 n` for the `n` records left, and RAX, the count if
every record matches, `((n + (2^61 - 1)) & (2^61 - 1)) + 1`. Then `subq %rbp, %rbx; jb .LBB19_88`
panics (`panic_fmt`, directive `749`) if the count exceeds the records left. It never does, the
records left being at least `1` and fewer than `2^32` (the hint records' count, `InputWith`):

- `run_all`: RAX is `n`;
- `run_next`: the loop goes on only while `j + 1 < n`, so `j ≤ n` throughout;
- `run_no_borrow`: `j ≤ n`, so `jb` is not taken.
-/

namespace ProverX64V3Clmul.Shim.StartK
open ProverX64V3Clmul.Shim.Start

@[expose] public section

/-- The sum `run_all` takes does not wrap. -/
theorem run_lt64 {x : Nat} (h : x < 2 ^ 32) : x + (2 ^ 61 - 1) < 2 ^ 64 :=
  Nat.lt_of_lt_of_le
    (Nat.add_lt_add_right
      (Nat.lt_trans h (Nat.pow_lt_pow_right (n := 61) (by decide) (by decide))) _)
    (by decide)

/-- **The run past every record** (`.LBB19_83`'s `leaq`, `andq`, `incq`): `((n + (2^61 - 1)) &
(2^61 - 1)) + 1` is `n`, for `1 ≤ n < 2^32`. -/
theorem run_all {n : BitVec 64} (h1 : 1 ≤ n.toNat) (h2 : n.toNat < 2 ^ 32) :
    ((n + 2305843009213693951#64) &&& 2305843009213693951#64) + 1#64 = n := by
  apply BitVec.eq_of_toNat_eq
  have hm : (2305843009213693951#64).toNat = 2 ^ 61 - 1 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_add, hm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (run_lt64 h2)]
  generalize n.toNat = x at h1 h2
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, (Nat.sub_add_cancel h1).symm⟩
  have hy : y < 2 ^ 61 :=
    Nat.lt_trans (Nat.lt_of_succ_lt h2) (Nat.pow_lt_pow_right (n := 61) (by decide) (by decide))
  rw [show y + 1 + (2 ^ 61 - 1) = y + 2 ^ 61 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy,
    show (1#64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h2 (Nat.pow_lt_pow_right (n := 64) (by decide) (by decide)))

/-- `88` times a count below `2^32` does not wrap. -/
theorem lt64_88 {x : Nat} (h : x < 2 ^ 32) : 88 * x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)

/-- **No borrow**: `rbx - rbp` at `.LBB19_87` does not borrow when the run's count `j` is at most
the records left `n` (`jb .LBB19_88`, the panic, not taken). -/
theorem run_no_borrow {n j : BitVec 64} (h : j.toNat ≤ n.toNat) : BitVec.ult n j = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]
  exact h

/-- **The run's loop goes on** (`.LBB19_84`): record `j` matched, `88 (j + 1)` not the end `88 n`,
so `j + 1 < n`. -/
theorem run_next {n j : Nat} (hj : j < n) (hn : n < 2 ^ 32)
    (hne : BitVec.ofNat 64 (88 * j) + 88#64 ≠ BitVec.ofNat 64 (88 * n)) : j + 1 < n := by
  refine Nat.lt_of_le_of_ne hj fun he ↦ hne ?_
  subst he
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (88#64).toNat = 88 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self j) (by decide))
      (lt64_88 hn)), show 88 * (j + 1) = 88 * j + 88 by omega]

end

end ProverX64V3Clmul.Shim.StartK
