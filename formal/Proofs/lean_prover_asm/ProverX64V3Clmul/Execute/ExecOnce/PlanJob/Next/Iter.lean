module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Entry

/-!
# `next` (x86-64): the iterator's steps

- `eval_cmpEq`, `eval_isZero`: the walks' conditions on numbers;
- the iterator's addresses (`hintAddr_eq_iff`, `listAddr_eq_iff`, `listAddr_ne_zero`);
- `PhA.leaf`: a leaf that writes only the frame and the iterator keeps `PhA`;
- `entry_step`, `front_step`, `list_step`: the entry, a list's next hint, the next list.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow Heapish Clean Within)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

/-! ## Conditions -/

section
variable [Kraken.Labels]

theorem eval_cmpEq {E : Env} {a b : Sym} :
    (SBool.cmp .eq .W64 a b).eval E = decide (a.eval E = b.eval E) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem eval_isZero {E : Env} {s : Sym} :
    (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval E = decide (s.eval E = 0#64) := by
  rw [eval_cmpEq]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rfl

end

/-! ## Addresses -/

theorem toNat_hintAddr {hp : Nat → BitVec 64} {i j n : Nat} (hnw : NoWrap (hp i) (40 * n))
    (hj : j < n) : (hintAddr hp i j).toNat = (hp i).toNat + 40 * j := by
  unfold NoWrap at hnw
  unfold hintAddr
  rw [toNat_add_ofNat _ _ (by omega)]

/-- Two hints' addresses of a list, `j ≤ n`, are equal only for the same hint. -/
theorem hintAddr_eq_iff {hp : Nat → BitVec 64} {i j n : Nat} (hnw : NoWrap (hp i) (40 * n))
    (h0 : hp i ≠ 0#64) (hj : j ≤ n) : hintAddr hp i j = hintAddr hp i n ↔ j = n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  unfold NoWrap at hnw
  have hp0 : 0 < (hp i).toNat := by
    rcases Nat.eq_zero_or_pos (hp i).toNat with h' | h'
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h')) h0
    · exact h'
  have := congrArg BitVec.toNat h
  unfold hintAddr at this
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  rcases Nat.lt_or_ge j n with hlt | hge
  · rw [Nat.mod_eq_of_lt (a := 40 * j) (by omega), Nat.mod_eq_of_lt (a := (hp i).toNat + 40 * j)
      (by omega)] at this
    by_cases hn : (hp i).toNat + 40 * n < 2 ^ 64
    · rw [Nat.mod_eq_of_lt (a := 40 * n) (by omega), Nat.mod_eq_of_lt hn] at this
      omega
    · have he : (hp i).toNat + 40 * n % 2 ^ 64 = 2 ^ 64 := by
        rw [Nat.mod_eq_of_lt (a := 40 * n) (by omega)]; omega
      rw [he, Nat.mod_self] at this
      omega
  · omega

/-- A list's address. -/
theorem toNat_listAddr {e : PlanEnv} {i : Nat} (hnw : NoWrap e.lists (32 * e.n)) (hi : i ≤ e.n) :
    (listAddr e i).toNat = (e.lists.toNat + 32 * i) % 2 ^ 64 := by
  unfold listAddr
  unfold NoWrap at hnw
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32 * i) (by omega)]

/-- Two lists' addresses, both at most the lists' count, are equal only for the same list. -/
theorem listAddr_eq_iff {e : PlanEnv} {i j : Nat} (hnw : NoWrap e.lists (32 * e.n))
    (h0 : e.lists ≠ 0#64) (hi : i ≤ e.n) (hj : j ≤ e.n) : listAddr e i = listAddr e j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hp0 : 0 < e.lists.toNat := by
    rcases Nat.eq_zero_or_pos e.lists.toNat with h' | h'
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h')) h0
    · exact h'
  have := congrArg BitVec.toNat h
  rw [toNat_listAddr hnw hi, toNat_listAddr hnw hj] at this
  unfold NoWrap at hnw
  have ha : e.lists.toNat + 32 * i ≤ 2 ^ 64 := by omega
  have hb : e.lists.toNat + 32 * j ≤ 2 ^ 64 := by omega
  rcases Nat.lt_or_ge (e.lists.toNat + 32 * i) (2 ^ 64) with h1 | h1 <;>
    rcases Nat.lt_or_ge (e.lists.toNat + 32 * j) (2 ^ 64) with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; omega
  · rw [Nat.mod_eq_of_lt h1, show e.lists.toNat + 32 * j = 2 ^ 64 by omega, Nat.mod_self] at this
    omega
  · rw [Nat.mod_eq_of_lt h2, show e.lists.toNat + 32 * i = 2 ^ 64 by omega, Nat.mod_self] at this
    omega
  · omega

/-- A list's address is null only past the last list, at the top of memory. -/
theorem listAddr_zero {e : PlanEnv} {i : Nat} (hnw : NoWrap e.lists (32 * e.n))
    (h0 : e.lists ≠ 0#64) (hi : i ≤ e.n) (h : listAddr e i = 0#64) : i = e.n := by
  have hp0 : 0 < e.lists.toNat := by
    rcases Nat.eq_zero_or_pos e.lists.toNat with h' | h'
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h')) h0
    · exact h'
  have := congrArg BitVec.toNat h
  rw [toNat_listAddr hnw hi] at this
  unfold NoWrap at hnw
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
  rcases Nat.lt_or_ge (e.lists.toNat + 32 * i) (2 ^ 64) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this; omega
  · omega

/-! ## The hints left -/

theorem rem_none_hi {ls : List (List RHint × Nat)} {hi : Nat} : (IterPos.mk hi hi none).rem ls = [] := by
  simp [IterPos.rem]

theorem rem_some_len {ls : List (List RHint × Nat)} {i hi : Nat} :
    (IterPos.mk i hi (some (lenOf ls (i - 1)))).rem ls = (IterPos.mk i hi none).rem ls := by
  simp [IterPos.rem, lenOf]

theorem rem_some {ls : List (List RHint × Nat)} {i hi j : Nat} {x : RHint}
    (hx : (ls.getD (i - 1) ([], 0)).1[j]? = some x) :
    (IterPos.mk i hi (some j)).rem ls = x :: (IterPos.mk i hi (some (j + 1))).rem ls := by
  obtain ⟨hj, hxj⟩ := List.getElem?_eq_some_iff.mp hx
  simp only [IterPos.rem]
  rw [List.drop_eq_getElem_cons hj, hxj, List.cons_append]

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
