module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Body1
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Loop1
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Pair1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Odd1

/-!
# `Closure1`: a pair of rows, and the last single row

- `Els`: the ghosts of the inputs are the challenge and the rows `2 s`, `2 s + 1` of `pairs`; `row_el`: then the elements of `elG` are row `s`;
- `els_of`: from the bytes of the rows of `pairs`; `o774`, `o1028`: the ends' ghosts are the rows' and the sums' words.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1 (code)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)

@[expose] public section

/-- The rows `2 s` and `2 s + 1` of `pairs`, whose names are `1 + i0`, ..., and the challenge. -/
structure Els (A : PairsIn) (g : Nat → BitVec 64) (s i0 : Nat) : Prop where
  c : inG g 0 = A.c
  lo : ∀ q (h : q < 4), inG g (1 + i0 + q) = A.pairs (2 * s) ⟨q, h⟩
  hi : ∀ q (h : q < 4), inG g (5 + i0 + q) = A.pairs (2 * s + 1) ⟨q, h⟩

/-- The ghosts of the sums' words at `c774`, in the registers and the frame: for the next pair, and past the pairs. -/
def ga774 (i : Nat) : Nat := [200, 203, 201, 204, 205, 206, 202, 207, 208, 209, 210, 211].getD i 0
def gx774 (i : Nat) : Nat := [200, 203, 201, 204, 205, 206, 202, 207, 212, 213, 214, 215].getD i 0

/-- The rows' names. -/
def names2 : List (List Nat) := [[24, 25, 26, 27], [28, 29, 30, 31]]

end

public section

theorem o774 : outC D e774 names2 (216 + ·) ga774 = true := by decide +kernel

theorem o774x : outC D e774 names2 (216 + ·) gx774 = true := by decide +kernel

theorem o774s : outC D e774 names2 (216 + ·) (240 + ·) = true := by decide +kernel

theorem o1028 : outC D e1028 [[24, 25, 26, 27]] (200 + ·) id = true := by decide +kernel

/-- The rows' words at the cuts. -/
theorem r774 : (List.range 24).all (fun j ↦ decide (⟨14, 8 * j, 8, .var (216 + j)⟩ ∈ c774.S.known)) = true := by decide +kernel

theorem r1028 : (List.range 12).all (fun j ↦ decide (⟨14, 8 * j, 8, .var (200 + j)⟩ ∈ c1028.S.known)) = true := by decide +kernel

/-- The inputs' words at the cuts. -/
theorem r164 : (pairW 4).all (fun w ↦ decide (⟨w.1, w.2.1, 8, .var w.2.2⟩ ∈ c164.S.known)) = true := by decide +kernel

theorem r813 : (pairW 2).all (fun w ↦ decide (⟨w.1, w.2.1, 8, .var w.2.2⟩ ∈ c813.S.known)) = true := by decide +kernel

theorem pairsSrc_row (cl pv pp cp : BitVec 64) (P n : Nat) (pairs : ℕ → Row) (c : F192) (s : Nat) (k : Fin 4) :
    (pairsSrc cl pv pp cp P n pairs c).row s k = interp (pairs (2 * s) k) (pairs (2 * s + 1) k) c := rfl

theorem rowOf_four (el : Nat → F192) (a b c d : Nat) : rowOf el [a, b, c, d] = ![el a, el b, el c, el d] := by
  funext k
  fin_cases k <;> rfl

/-- **The elements are the step's row.** -/
theorem row_el {A : PairsIn} {n s : Nat} {g : Nat → BitVec 64} :
    (Els A g s 0 → rowOf (elG g) [24, 25, 26, 27] = (srcOf A n).row s) ∧ (Els A g s 8 → rowOf (elG g) [28, 29, 30, 31] = (srcOf A n).row s) := by
  have key : ∀ {q i0 : Nat} (hq : q < 4), Els A g s i0 → interp (inG g (1 + i0 + q)) (inG g (5 + i0 + q)) (inG g 0) = (srcOf A n).row s ⟨q, hq⟩ :=
    fun {q i0} hq h ↦ by
      rw [h.lo _ hq, h.hi _ hq, h.c]
      exact (pairsSrc_row _ _ _ _ _ _ _ _ _ _).symm
  have e : ∀ o, 24 ≤ o → o < 32 → ∀ a, a = 1 + 8 * ((o - 24) / 4) + (o - 24) % 4 → elG g o = interp (inG g a) (inG g (a + 4)) (inG g 0) :=
    fun o h1 h2 a ha ↦ by subst ha; exact ite_eq_left ⟨h1, h2⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [rowOf_four] <;> funext k <;> obtain ⟨q, hq⟩ := k <;> interval_cases q
  · exact (e 24 (by decide) (by decide) 1 rfl).trans (key (q := 0) (i0 := 0) hq h)
  · exact (e 25 (by decide) (by decide) 2 rfl).trans (key (q := 1) (i0 := 0) hq h)
  · exact (e 26 (by decide) (by decide) 3 rfl).trans (key (q := 2) (i0 := 0) hq h)
  · exact (e 27 (by decide) (by decide) 4 rfl).trans (key (q := 3) (i0 := 0) hq h)
  · exact (e 28 (by decide) (by decide) 9 rfl).trans (key (q := 0) (i0 := 8) hq h)
  · exact (e 29 (by decide) (by decide) 10 rfl).trans (key (q := 1) (i0 := 8) hq h)
  · exact (e 30 (by decide) (by decide) 11 rfl).trans (key (q := 2) (i0 := 8) hq h)
  · exact (e 31 (by decide) (by decide) 12 rfl).trans (key (q := 3) (i0 := 8) hq h)

section
variable [Kraken.Labels] {x : Cx} {A : PairsIn}

/-- **The rows of `pairs` that `m` steps from `s` on read**, from their bytes. -/
theorem els_of (h : Hyp x A) {g : Nat → BitVec 64} {d : MachineData} (hK : Keep x d) (hc : Holds g (cstS x A)) {s m : Nat} (hs : s + m ≤ x.n)
    (kn : ∀ j < 24 * m, ∀ i < 8, d.dmem.get? (A.pp + BitVec.ofNat 64 (192 * s) + BitVec.ofNat 64 (8 * j + i)) = some (Sym.byteOf (g (103 + j)) i)) :
    ∀ r < m, Els A g (s + r) (8 * r) := by
  obtain ⟨-, -, hp, -, h2, -, -, w3, -⟩ := h.src_inv
  obtain ⟨-, -, c0, c1, c2⟩ := (Holds.vals hc)
  have hn := h.geo.rowsN
  have w3' := w3
  unfold NoWrap at w3'
  -- element `q` of row `j` of `pairs`
  have el : ∀ {j q i : Nat} (hq : q < 4), 2 * s ≤ j → j < 2 * (s + m) → i = 1 + 4 * (j - 2 * s) + q → inG g i = A.pairs j ⟨q, hq⟩ :=
    fun {j q i} hq h1 h3 hi ↦ by
      have hw : NoWrap (A.pp + BitVec.ofNat 64 (96 * j)) (24 * 4) := (noWrap_sub w3 (by omega) (by decide)).1
      have hin : ∀ p, InRange (A.pp + BitVec.ofNat 64 (96 * j)) (24 * 4) p → x.R p := fun p hp' ↦ by
        have hp2 : (p - (A.pp + BitVec.ofNat 64 (96 * j))).toNat < 24 * 4 := hp'
        have := inRange_ofNat (a := A.pp) (n := 96 * A.P) (i := 96 * j + (p - (A.pp + BitVec.ofNat 64 (96 * j))).toNat) (by omega) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BarFix.at_off] at this
        exact h.rd (.inr (.inr (.inl this)))
      have hb := elt_bytes h.toGood hK (hp j (by omega)) hw hin (j := q) hq rfl
      have hd : (if h : q < 4 then A.pairs j ⟨q, h⟩ else ⟨0, 0, 0⟩) = A.pairs j ⟨q, hq⟩ := dite_eq_left hq
      rw [hd] at hb
      refine inG_of hb fun r hr o ho ↦ ?_
      have hk := kn (12 * (j - 2 * s) + 3 * q + r) (by omega) o ho
      rw [show 103 + (12 * (j - 2 * s) + 3 * q + r) = 100 + 3 * i + r by omega] at hk
      rw [← hk]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [show 96 * j + 24 * q + (8 * r + o) = 192 * s + (8 * (12 * (j - 2 * s) + 3 * q + r) + o) by omega]
  intro r hr
  refine ⟨?_, fun q hq ↦ el hq (by omega) (by omega) (by omega), fun q hq ↦ el hq (by omega) (by omega) (by omega)⟩
  show (⟨g 100, g 101, g 102⟩ : F192) = A.c
  rw [c0, c1, c2]

end

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
