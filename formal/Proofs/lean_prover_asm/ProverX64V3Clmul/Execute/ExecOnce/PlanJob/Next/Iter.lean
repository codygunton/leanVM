module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Entry

/-!
# `next` (x86-64): the iterator's steps

- `eval_cmpEq`, `eval_isZero`: the walks' conditions on numbers;
- the iterator's addresses (`hintAddr_eq_iff`, `listAddr_eq_iff`, `listAddr_zero`);
- the hints left at a position (`rem_none_hi`, `rem_some_len`, `rem_some`).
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

/-! ## Addresses

The addresses are compared as offsets from one base (`offset_inj`), so no step reasons about a sum modulo `2 ^ 64`. -/

/-- Offsets below `2 ^ 64` from one base give one address only when they are equal. -/
theorem offset_inj {b : BitVec 64} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : b + BitVec.ofNat 64 x = b + BitVec.ofNat 64 y) : x = y := by
  have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp h)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1

/-- An offset within a range that does not wrap around, from a base that is not null, is below `2 ^ 64`. -/
theorem offset_lt {b : BitVec 64} {x m : Nat} (h0 : b ≠ 0#64) (hnw : NoWrap b m) (hx : x ≤ m) : x < 2 ^ 64 := by
  have hb : 0 < b.toNat := Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
  unfold NoWrap at hnw
  omega

theorem toNat_hintAddr {hp : Nat → BitVec 64} {i j n : Nat} (hnw : NoWrap (hp i) (40 * n))
    (hj : j < n) : (hintAddr hp i j).toNat = (hp i).toNat + 40 * j := by
  unfold NoWrap at hnw
  exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)

/-- Two hints' addresses of a list, `j ≤ n`, are equal only for the same hint. -/
theorem hintAddr_eq_iff {hp : Nat → BitVec 64} {i j n : Nat} (hnw : NoWrap (hp i) (40 * n))
    (h0 : hp i ≠ 0#64) (hj : j ≤ n) : hintAddr hp i j = hintAddr hp i n ↔ j = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : 40 * j = 40 * n :=
    offset_inj (offset_lt h0 hnw (Nat.mul_le_mul_left 40 hj)) (offset_lt h0 hnw (Nat.le_refl _)) h
  omega

/-- Two lists' addresses, both at most the lists' count, are equal only for the same list. -/
theorem listAddr_eq_iff {e : PlanEnv} {i j : Nat} (hnw : NoWrap e.lists (32 * e.n))
    (h0 : e.lists ≠ 0#64) (hi : i ≤ e.n) (hj : j ≤ e.n) : listAddr e i = listAddr e j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : 32 * i = 32 * j := offset_inj (offset_lt h0 hnw (Nat.mul_le_mul_left 32 hi))
    (offset_lt h0 hnw (Nat.mul_le_mul_left 32 hj)) h
  omega

/-- A list's address is null only past the last list, at the top of memory. -/
theorem listAddr_zero {e : PlanEnv} {i : Nat} (hnw : NoWrap e.lists (32 * e.n))
    (h0 : e.lists ≠ 0#64) (hi : i ≤ e.n) (h : listAddr e i = 0#64) : i = e.n := by
  by_cases h1 : e.lists.toNat + 32 * i < 2 ^ 64
  · refine absurd (BitVec.eq_of_toNat_eq ?_) h0
    have h2 : (listAddr e i).toNat = e.lists.toNat + 32 * i := NativeRustcX64.Sym.toNat_add_ofNat _ _ h1
    rw [h] at h2
    exact Nat.eq_zero_of_add_eq_zero_right h2.symm
  · clear h
    unfold NoWrap at hnw
    omega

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
