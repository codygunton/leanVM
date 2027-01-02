module

public import ProverAsm.Bus.X64.Table.Prove.Form.Math
import Mathlib.Data.List.Basic

/-!
# The insertion sort and the removal of repeats, on the whole buffer

- `SrtTo U k M`: the buffer `M` has the numbers `U`, its first `k` sorted. `Ins U k q x M`: of `k` sorted numbers those from `q` on have moved up, `x` is to be written at place `q`.
- `Dup S w r M`: of the sorted `S`, the first `r` numbers are read, and without their repeats they are the first `w` of `M`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open ProverAsm.Model.Table LeanVM.Parameters

@[expose] public section

/-- The first `k` numbers are sorted. -/
def SrtTo (U : List Nat) (k : Nat) (M : List Nat) : Prop := k ≤ M.length ∧ (M.take k).Pairwise (· ≤ ·) ∧ M.Perm U

/-- **The hole is at `q`**, for `x`. -/
def Ins (U : List Nat) (k q x : Nat) (M : List Nat) : Prop := ∃ S R y, S.length = k ∧ q ≤ k ∧ S.Pairwise (· ≤ ·) ∧ M = S.take q ++ y :: (S.drop q ++ R) ∧ (∀ z ∈ S.drop q, x ≤ z) ∧ (S ++ x :: R).Perm U

/-- **`r` numbers are read, `w` kept.** -/
def Dup (S : List Nat) (w r : Nat) (M : List Nat) : Prop := M.length = S.length ∧ M.take w = dedupSorted (S.take r) ∧ M.drop r = S.drop r ∧ 1 ≤ w ∧ w ≤ r ∧ r ≤ S.length

end

public section
variable {U S M : List Nat} {k q x w r : Nat}

theorem getD_at {l1 l2 : List Nat} {y : Nat} (h : l1.length = q) : (l1 ++ y :: l2).getD q 0 = y := by
  subst h
  simp [List.getD_eq_getElem?_getD]

theorem SrtTo.ins (h : SrtTo U k M) (hk : k < M.length) : Ins U k k (M.getD k 0) M := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl : (M.take k).length = k := by rw [List.length_take]; omega
  have e : M = M.take k ++ M.getD k 0 :: M.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k M, List.drop_eq_getElem_cons hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  refine ⟨M.take k, M.drop (k + 1), M.getD k 0, hl, le_rfl, h2, ?_, ?_, ?_⟩
  · rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]; exact e
  · rw [List.drop_of_length_le (by omega)]; exact fun _ h ↦ absurd h List.not_mem_nil
  · rw [← e]; exact h3

theorem Ins.len (h : Ins U k q x M) : q ≤ k ∧ k < M.length := by
  obtain ⟨S, R, y, h1, h2, -, rfl, -⟩ := h
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

theorem Ins.length_eq (h : Ins U k q x M) : M.length = U.length := by
  obtain ⟨S, R, y, h1, h2, -, rfl, -, h4⟩ := h
  rw [← h4.length_eq]
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

theorem Ins.x_mem (h : Ins U k q x M) : x ∈ U := by
  obtain ⟨S, R, y, -, -, -, -, -, h⟩ := h
  exact h.mem_iff.mp (by simp)

theorem Ins.get (h : Ins U k (q + 1) x M) : M.getD q 0 ∈ U := by
  obtain ⟨S, R, y, h1, h2, -, rfl, -, h⟩ := h
  have hq : q < S.length := by omega
  refine h.mem_iff.mp (List.mem_append_left _ ?_)
  rw [take_succ_eq S hq, List.append_assoc, List.singleton_append, getD_at (by rw [List.length_take]; omega)]
  exact List.getElem_mem hq

/-- **A greater number moves up.** -/
theorem Ins.shift (h : Ins U k (q + 1) x M) (hlt : x ≤ M.getD q 0) : Ins U k q x (M.set (q + 1) (M.getD q 0)) := by
  obtain ⟨S, R, y, h1, h2, h3, rfl, h4, h5⟩ := h
  have hq : q < S.length := by omega
  have hl : (S.take q).length = q := by rw [List.length_take]; omega
  have e : S.take (q + 1) ++ y :: (S.drop (q + 1) ++ R) = S.take q ++ S[q] :: (y :: (S.drop (q + 1) ++ R)) := by rw [take_succ_eq S hq, List.append_assoc, List.singleton_append]
  rw [e, getD_at hl] at hlt
  rw [e, getD_at hl]
  refine ⟨S, R, S[q], h1, by omega, h3, ?_, ?_, h5⟩
  · rw [List.drop_eq_getElem_cons hq, List.set_append_right _ _ (by omega), hl, show q + 1 - q = 1 by omega]
    rfl
  · rw [List.drop_eq_getElem_cons hq]
    exact fun z hz ↦ (List.mem_cons.mp hz).elim (fun e ↦ e ▸ hlt) (h4 z)

/-- **The number is inserted.** -/
theorem Ins.done (h : Ins U k q x M) (hx : q = 0 ∨ M.getD (q - 1) 0 ≤ x) : SrtTo U (k + 1) (M.set q x) := by
  obtain ⟨S, R, y, h1, h2, h3, rfl, h4, h5⟩ := h
  have hl : (S.take q).length = q := by rw [List.length_take]; omega
  have e : (S.take q ++ y :: (S.drop q ++ R)).set q x = (S.take q ++ x :: S.drop q) ++ R := by
    rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, List.append_assoc]; rfl
  have hlo : ∀ y ∈ S.take q, y ≤ x := by
    rcases hx with rfl | hx
    · simp
    intro z hz
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hz
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have hp : p < S.length := by omega
    rw [Nat.add_sub_cancel, take_succ_eq S hp, List.append_assoc, List.singleton_append, getD_at (by rw [List.length_take]; omega)] at hx
    rw [take_succ_eq S hp] at hz
    rcases List.mem_append.mp hz with hz | hz
    · have h6 := (List.pairwise_append.mp (by rw [List.take_append_drop]; exact h3 : (S.take p ++ S.drop p).Pairwise (· ≤ ·))).2.2 z hz S[p] (by rw [List.drop_eq_getElem_cons hp]; exact List.mem_cons_self)
      omega
    · rw [List.mem_singleton.mp hz]; exact hx
  obtain ⟨h6, h7⟩ := sorted_insertAt h3 hlo h4
  have hl2 : (S.take q ++ x :: S.drop q).length = k + 1 := by rw [h7.length_eq, List.length_append, h1]; rfl
  rw [e]
  refine ⟨by rw [List.length_append]; omega, by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; exact h6, ?_⟩
  refine (h7.append_right R).trans ?_
  rw [List.append_assoc]; exact h5

/-- **The number is where it should be.** -/
theorem SrtTo.more (h : SrtTo U k M) (hk : k < M.length) (hx : k = 0 ∨ M.getD (k - 1) 0 ≤ M.getD k 0) : SrtTo U (k + 1) M := by
  have := (h.ins hk).done hx
  have e : M.set k (M.getD k 0) = M := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.set_getElem_self hk
  rwa [e] at this

theorem srtTo_one (h : 1 ≤ M.length) : SrtTo M 1 M := ⟨h, by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h)
  simp, .refl _⟩

theorem SrtTo.all (h : SrtTo U M.length M) : M.Pairwise (· ≤ ·) ∧ M.Perm U := ⟨by have := h.2.1; rwa [List.take_length] at this, h.2.2⟩

theorem SrtTo.mem (h : SrtTo U k M) {i : Nat} (hi : i < M.length) : M.getD i 0 ∈ U := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact h.2.2.mem_iff.mp (List.getElem_mem hi)

/-! ## The repeats -/

theorem Dup.start (h : 1 ≤ S.length) : Dup S 1 1 S := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h)
  exact ⟨rfl, by simp [dedupSorted], rfl, le_rfl, le_rfl, h⟩

theorem getD_eq' {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- The next number is the sorted list's. -/
theorem Dup.get (h : Dup S w r M) {i : Nat} (hi : r ≤ i) (hl : i < S.length) : M.getD i 0 = S[i] := by
  have h1 := congrArg (fun l ↦ l[i - r]?) h.2.2.1
  simp only [List.getElem?_drop, show r + (i - r) = i by omega] at h1
  rw [List.getD_eq_getElem?_getD, h1, List.getElem?_eq_getElem hl]; rfl

/-- The last one kept is the last one read. -/
theorem Dup.last (h : Dup S w r M) : M.getD (w - 1) 0 = S.getD (r - 1) 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h7 := congrArg List.getLast? h2
  rw [getLast?_dedupSorted, List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.length_take, List.length_take, List.getElem?_take, List.getElem?_take, show min w M.length = w by omega, show min r S.length = r by omega, ite_eq_left (by omega), ite_eq_left (by omega)] at h7
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h7]

theorem Dup.same (h : Dup S w r M) (hr : r < S.length) (he : M.getD r 0 = M.getD (w - 1) 0) : Dup S w (r + 1) M := by
  have hl := h.last
  have hg := h.get le_rfl hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, ?_, ?_, h4, by omega, hr⟩
  · rw [dedupSorted_take_succ S hr (by omega), ite_eq_left, h2]
    rw [← getD_eq' (show r - 1 < S.length by omega), ← hl, ← hg, he]
  · rw [← List.drop_drop, h3, List.drop_drop]

theorem Dup.fresh (h : Dup S w r M) (hr : r < S.length) (he : M.getD r 0 ≠ M.getD (w - 1) 0) {x : Nat} (hx : x = M.getD r 0) : Dup S (w + 1) (r + 1) (M.set w x) := by
  have hl := h.last
  have hg := h.get le_rfl hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rw [List.length_set, h1], ?_, ?_, by omega, by omega, hr⟩
  · have hw : w < (M.set w x).length := by rw [List.length_set]; omega
    rw [dedupSorted_take_succ S hr (by omega), ite_eq_right, take_succ_eq _ hw, List.take_set_of_le le_rfl, h2, List.getElem_set_self, hx, hg]
    rw [← getD_eq' (show r - 1 < S.length by omega), ← hl, ← hg]
    exact fun e ↦ he e.symm
  · rw [List.drop_set_of_lt (by omega), ← List.drop_drop, h3, List.drop_drop]

theorem Dup.keep (h : Dup S w w M) (hr : w < S.length) (he : M.getD w 0 ≠ M.getD (w - 1) 0) : Dup S (w + 1) (w + 1) M := by
  have := h.fresh hr he rfl
  have e : M.set w (M.getD w 0) = M := by
    have hw : w < M.length := by rw [h.1]; exact hr
    rw [getD_eq' hw]
    exact List.set_getElem_self hw
  rwa [e] at this

/-- **All are read.** -/
theorem Dup.all (h : Dup S w S.length M) : M = dedupSorted S ++ M.drop w ∧ (dedupSorted S).length = w := by
  have h2 := h.2.1
  rw [List.take_length] at h2
  exact ⟨by rw [← h2, List.take_append_drop], by rw [← h2, List.length_take]; have := h.1; have := h.2.2.2.2.1; omega⟩

end

end ProverAsm.Bus.X64.Table.Prove.Form
