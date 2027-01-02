module

public import ProverAsm.Bus.X64.Sort.QsB.Model
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`: a part read from the scratch's back

`Bk`: after `i` of the `r` words: word `q + t` of the slice is the scratch's word `l - 1 - t`. `Bk.one`, `Bk.four`, `Bk.sixteen`: a turn of each loop.
-/

namespace ProverAsm.Bus.X64.Sort.QsB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells

@[expose] public section

/-- **After `i` of the `r` words** to the slice from `q` on, the last of the scratch's first `l` words first. -/
structure Bk (B0 B : Abs) (q l r i : Nat) : Prop where
  v : ∀ t < i, B.M (.v (q + t)) = B0.M (.b (l - 1 - t))
  o : ∀ x, (∀ t < r, x ≠ .v (q + t)) → B.M x = B0.M x

end

public section

variable {B0 B C : Abs} {q l r i : Nat}

private theorem Bk.more {n : Nat} (h : Bk B0 B q l r i) (hi : i + n ≤ r) (h1 : ∀ t < n, C.M (.v (q + i + t)) = B.M (.b (l - 1 - (i + t)))) (h2 : ∀ x, (∀ t < n, x ≠ .v (q + i + t)) → C.M x = B.M x) : Bk B0 C q l r (i + n) := by
  refine ⟨fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases c : t < i
    · rw [h2 _ fun j hj ↦ by simp only [ne_eq, Loc.v.injEq]; omega]; exact h.v t c
    · have := h1 (t - i) (by omega)
      rw [show q + i + (t - i) = q + t by omega, show i + (t - i) = t by omega] at this
      rw [this]; exact h.o _ fun j hj ↦ by simp
  · rw [h2 _ fun j hj ↦ by rw [Nat.add_assoc]; exact hx _ (by omega)]; exact h.o x hx

theorem Bk.one (h : Bk B0 B q l r i) (hi : i < r) (hM : ∀ x, C.M x = if x = .v (q + i) then B.M (.b (l - 1 - i)) else B.M x) : Bk B0 C q l r (i + 1) :=
  h.more hi (fun t ht ↦ by
    obtain rfl : t = 0 := by omega
    rw [Nat.add_zero, Nat.add_zero, hM, ite_eq_left rfl]) fun x hx ↦ by
    have h0 : x ≠ .v (q + i) := hx 0 (by decide)
    rw [hM, ite_eq_right h0]

theorem Bk.four (h : Bk B0 B q l r i) (hi : i + 4 ≤ r) (hl : i + 4 ≤ l) (hM : ∀ x, C.M x = if x = .v (q + i + 3) then B.M (.b (l - 4 - i)) else if x = .v (q + i + 2) then B.M (.b (l - 4 - i + 1)) else if x = .v (q + i + 1) then B.M (.b (l - 4 - i + 2)) else if x = .v (q + i) then B.M (.b (l - 4 - i + 3)) else B.M x) : Bk B0 C q l r (i + 4) := by
  refine h.more hi (fun t ht ↦ ?_) fun x hx ↦ ?_
  · rw [show l - 1 - (i + t) = l - 4 - i + (3 - t) by omega, hM]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
    all_goals simp [Nat.add_assoc]
  · have h0 : x ≠ .v (q + i) := hx 0 (by decide)
    rw [hM]; simp only [hx, h0, Nat.reduceLT, ↓reduceIte]

set_option maxHeartbeats 1000000 in
theorem Bk.sixteen (h : Bk B0 B q l r i) (hi : i + 16 ≤ r) (hl : i + 16 ≤ l)
    (hM : ∀ x, C.M x = if x = .v (q + i + 15) then B.M (.b (l - 16 - i)) else if x = .v (q + i + 14) then B.M (.b (l - 16 - i + 1)) else if x = .v (q + i + 13) then B.M (.b (l - 16 - i + 2)) else if x = .v (q + i + 12) then B.M (.b (l - 16 - i + 3)) else if x = .v (q + i + 11) then B.M (.b (l - 16 - i + 4)) else if x = .v (q + i + 10) then B.M (.b (l - 16 - i + 5)) else if x = .v (q + i + 9) then B.M (.b (l - 16 - i + 6)) else if x = .v (q + i + 8) then B.M (.b (l - 16 - i + 7)) else if x = .v (q + i + 7) then B.M (.b (l - 16 - i + 8)) else if x = .v (q + i + 6) then B.M (.b (l - 16 - i + 9)) else if x = .v (q + i + 5) then B.M (.b (l - 16 - i + 10)) else if x = .v (q + i + 4) then B.M (.b (l - 16 - i + 11)) else if x = .v (q + i + 3) then B.M (.b (l - 16 - i + 12)) else if x = .v (q + i + 2) then B.M (.b (l - 16 - i + 13)) else if x = .v (q + i + 1) then B.M (.b (l - 16 - i + 14)) else if x = .v (q + i) then B.M (.b (l - 16 - i + 15)) else B.M x) : Bk B0 C q l r (i + 16) := by
  refine h.more hi (fun t ht ↦ ?_) fun x hx ↦ ?_
  · rw [show l - 1 - (i + t) = l - 16 - i + (15 - t) by omega, hM]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [Nat.add_assoc]
  · have h0 : x ≠ .v (q + i) := hx 0 (by decide)
    rw [hM]; simp only [hx, h0, Nat.reduceLT, ↓reduceIte]

/-- The test of the bits `4` and `8`. -/
theorem test12 {r : Nat} (hr : r < 257) : cop .eq .W8 (bop .and .W8 (BitVec.ofNat 64 r) 12#64) 0#64 = decide (r % 16 < 4) := by
  have h : ∀ r < 257, cop .eq .W8 (bop .and .W8 (BitVec.ofNat 64 r) 12#64) 0#64 = decide (r % 16 < 4) := by decide +kernel
  exact h r hr

theorem shl3 (x : BitVec 64) : bop .shl .W64 x 3#64 = x * 8#64 := shl_mul x (j := 3) (by decide)
theorem sub_64 (x : BitVec 64) : x + BitVec.ofNat 64 18446744073709551552 = x - BitVec.ofNat 64 64 := by rw [BitVec.sub_eq_add_neg]; rfl
theorem sub_96 (x : BitVec 64) : x + BitVec.ofNat 64 18446744073709551520 = x - BitVec.ofNat 64 96 := by rw [BitVec.sub_eq_add_neg]; rfl

end

#guard_axioms Bk.sixteen
#guard_axioms test12

end ProverAsm.Bus.X64.Sort.QsB
