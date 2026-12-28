module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Iface
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Model

/-!
# `walk::<Segment>`'s `KECCAK` handler: the placed write's put, as writes

The put (`putRun`) of the cells `base + j` with `place_value`'s words is `Unplaced.wrun` of the
words as `E`s (`wv`): its first `j` steps (`putRun_take`), all of them (`putRun_all`). So the
unplaced write's facts on `wrun` (the own ranges, the rows' counts, `nbump`, the counts' room)
hold for it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced (wrun wstep wrun_succ)

@[expose] public section

/-- **`place_value`'s word `j` as `put` writes it**: its two limbs, the third zero. -/
def wv (ws : List (K × K)) (j : Nat) : E :=
  E.ofLimbs (ws[j]?.getD (0, 0)).1 (ws[j]?.getD (0, 0)).2 0

end

public section

/-- **The put's first `j` steps** are `wrun`'s. -/
theorem putRun_take {base n : Nat} {ws : List (K × K)} (hn : ws.length = n) (s : SegMem GPow) :
    ∀ j ≤ n, putRun ((((List.range n).map (base + ·)).zip ws).take j) s =
      wrun base (wv ws) s j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hget : (((List.range n).map (base + ·)).zip ws)[j]? =
        some (base + j, ws[j]?.getD (0, 0)) := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega)]
      simp
    have ih' := ih (by omega)
    simp only [putRun] at ih' ⊢
    rw [List.take_add_one, hget, Option.toList_some, List.foldl_append, ih', List.foldl_cons,
      List.foldl_nil, wrun_succ]
    rfl

/-- **The put** is `wrun` of all `n` words. -/
theorem putRun_all {base n : Nat} {ws : List (K × K)} (hn : ws.length = n) (s : SegMem GPow) :
    putRun (((List.range n).map (base + ·)).zip ws) s = wrun base (wv ws) s n := by
  rw [← putRun_take hn s n le_rfl, List.take_of_length_le (by simp [hn])]

/-- `place_value`'s words: one per cell. -/
theorem placedWords_length (lanes : KeccakState) (cc : Fin 8) (base : Nat) (s : SegMem GPow) :
    (placedWords lanes cc base s).length = placedCells cc := by
  simp [placedWords, placeValue_length, priorOf, getRun_length]

/-- **The put of `placedWords`** is `wrun`. -/
theorem putRun_placed (lanes : KeccakState) (cc : Fin 8) (base : Nat) (s s' : SegMem GPow) :
    putRun ((outs cc base).zip (placedWords lanes cc base s)) s' =
      wrun base (wv (placedWords lanes cc base s)) s' (placedCells cc) :=
  putRun_all (placedWords_length lanes cc base s) s'

/-- A put's word's limbs: the word's. -/
theorem wv_c0 (ws : List (K × K)) {j : Nat} (hj : j < ws.length) :
    (wv ws j).c0 = ws[j].1 := by
  rw [wv, List.getElem?_eq_getElem hj, Option.getD_some]

theorem wv_c1 (ws : List (K × K)) {j : Nat} (hj : j < ws.length) :
    (wv ws j).c1 = ws[j].2 := by
  rw [wv, List.getElem?_eq_getElem hj, Option.getD_some]

theorem wv_c2 (ws : List (K × K)) (j : Nat) : (wv ws j).c2.lane.toNat = 0 := rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
