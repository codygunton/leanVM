module

public import ProverX64V3Clmul.Execute.SegWalk.ShortNames
import Mathlib.Data.Finset.Card
import ProverAsm.Heavy

/-!
# Few bytes have no long name

`Covered X N`: the bytes `X` lie in regions of `N` bytes together. `Covered.noLong`: with fewer than `2 ^ 59` bytes, no `2 ^ 59` consecutive bytes are all in `X`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)

/-- **The bytes `X` lie in regions of at most `N` bytes together.** -/
@[expose] public def Covered (X : BitVec 64 → Prop) (N : Nat) : Prop := ∃ l : List Region, (∀ p, X p → InRegions l p) ∧ (l.map (·.2)).sum ≤ N

public section

namespace Covered

variable {X Y : BitVec 64 → Prop} {N M : Nat}

theorem regions (l : List Region) : Covered (InRegions l) (l.map (·.2)).sum := ⟨l, fun _ h ↦ h, Nat.le_refl _⟩

theorem range (a : BitVec 64) (n : Nat) : Covered (InRange a n) n := ⟨[(a, n)], fun _ h ↦ ⟨_, List.mem_singleton_self _, h⟩, by simp⟩

theorem mono (h : Covered X N) (hs : ∀ p, Y p → X p) (hn : N ≤ M) : Covered Y M :=
  have ⟨l, h1, h2⟩ := h
  ⟨l, fun p hp ↦ h1 p (hs p hp), h2.trans hn⟩

theorem none : Covered (fun _ ↦ False) 0 := ⟨[], fun _ h ↦ h.elim, Nat.le_refl _⟩

theorem or (h : Covered X N) (h' : Covered Y M) : Covered (fun p ↦ X p ∨ Y p) (N + M) := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨l', h3, h4⟩ := h'
  refine ⟨l ++ l', fun p hp ↦ ?_, by rw [List.map_append, List.sum_append]; omega⟩
  rcases hp with hp | hp
  · obtain ⟨r, hr, hq⟩ := h1 p hp
    exact ⟨r, List.mem_append_left _ hr, hq⟩
  · obtain ⟨r, hr, hq⟩ := h3 p hp
    exact ⟨r, List.mem_append_right _ hr, hq⟩

/-- **For each element of a list**, by its index. -/
theorem index {α : Type} {f : α → Nat} : ∀ {xs : List α} {Z : Nat → α → BitVec 64 → Prop}, (∀ j (hj : j < xs.length), Covered (Z j xs[j]) (f xs[j])) →
    Covered (fun p ↦ ∃ j, ∃ hj : j < xs.length, Z j xs[j] p) (xs.map f).sum
  | [], _, _ => none.mono (fun _ ⟨_, hj, _⟩ ↦ absurd hj (Nat.not_lt_zero _)) (Nat.le_refl _)
  | x :: xs, Z, h => by
    refine ((h 0 (Nat.succ_pos _)).or (index (Z := fun j ↦ Z (j + 1)) fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj))).mono (fun p ⟨j, hj, hp⟩ ↦ ?_) (by simp)
    cases j with
    | zero => exact .inl hp
    | succ j => exact .inr ⟨j, Nat.lt_of_succ_lt_succ hj, hp⟩

open Classical in
private theorem card_le : ∀ {l : List Region} {S : Finset (BitVec 64)}, (∀ p ∈ S, InRegions l p) → S.card ≤ (l.map (·.2)).sum
  | [], S, h => by
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun p hp ↦ by obtain ⟨r, hr, -⟩ := h p hp; cases hr)]
    exact Nat.zero_le _
  | r :: l, S, h => by
    have h1 : (S.filter (InRange r.1 r.2)).card ≤ r.2 := by
      refine (Finset.card_le_card_of_injOn (t := Finset.range r.2) (fun p ↦ (p - r.1).toNat) (fun p hp ↦ ?_) fun p _ q _ e ↦ ?_).trans (Finset.card_range _).le
      · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      · have e' : p - r.1 = q - r.1 := BitVec.eq_of_toNat_eq e
        rw [← BitVec.sub_add_cancel p r.1, e', BitVec.sub_add_cancel]
    have h2 := card_le (l := l) (S := S.filter fun p ↦ ¬ InRange r.1 r.2 p) fun p hp ↦ by
      obtain ⟨hp, hn⟩ := Finset.mem_filter.mp hp
      obtain ⟨q, hq, hin⟩ := h p hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd hin hn
      · exact ⟨q, hq, hin⟩
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (InRange r.1 r.2)
    rw [List.map_cons, List.sum_cons]
    omega

/-- **Fewer than `2 ^ 59` bytes have no long name.** -/
theorem noLong (h : Covered X N) (hN : N < 2 ^ 59) : NoLong X := fun a n _ hX ↦ by
  by_contra hn
  obtain ⟨l, h1, h2⟩ := h
  have hc : ((Finset.range (N + 1)).image fun i ↦ a + BitVec.ofNat 64 i).card = N + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    have hi := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have e := congrArg BitVec.toNat (BitVec.add_right_inj a |>.mp e)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
    omega
  have := card_le (l := l) (S := (Finset.range (N + 1)).image fun i ↦ a + BitVec.ofNat 64 i) fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact h1 _ (hX i (by have := Finset.mem_range.mp hi; omega))
  omega

end Covered

end

end ProverX64V3Clmul.Execute.SegWalk

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Covered.index
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Covered.noLong
