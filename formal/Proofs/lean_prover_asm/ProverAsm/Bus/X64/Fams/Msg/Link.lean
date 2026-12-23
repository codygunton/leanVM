module

public import ProverAsm.Bus.X64.Fams.Msg.Block
public import ProverAsm.Model.Gkr.Products.Rows

/-!
# `fold_and_message_scalar`'s task: the message part's message is the task's

The message part sums `round_message_scalar`'s window over the scalars `famsV` (the stage's rows, the
identity row past the rows): `rmsWindow 16 pairs identityPairs eq (famsV …) index`. That is
`foldAndMessageTask`'s message (`famsMsg`): the stage the model builds holds `stEl` (`stage_stEl`),
so the two sums' terms agree on the task's pairs (`sumFrom_congr`, `sumOpenRuns_congr`).
-/

namespace ProverAsm.Bus.X64.Fams

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Rms (pairX)

public section

/-- `SplitEq::sum`'s blocks from `start` on read only the terms from `lo` to `stop`. -/
theorem sumFrom_congr (eq : SplitEq) {stop lo : Nat} {t t' : Nat → E → Msg}
    (h : ∀ p w, lo ≤ p → p < stop → t p w = t' p w) :
    ∀ fuel start, lo ≤ start → eq.sumFrom stop t fuel start = eq.sumFrom stop t' fuel start
  | 0, _, _ => rfl
  | fuel + 1, start, hs => by
    rw [SplitEq.sumFrom, SplitEq.sumFrom]
    split
    · rename_i hlt
      have hpk : 0 < 2 ^ eq.loBits := Nat.two_pow_pos _
      have := Nat.lt_div_mul_add (a := start) hpk
      dsimp only
      rw [sumFrom_congr eq h fuel _ (by rw [Nat.succ_mul]; omega)]
      rw [List.foldl_ext _ (fun acc p => add4 acc (t' p (eq.lo.getD (p % 2 ^ eq.loBits) 0))) _ fun acc p hp => by
        rw [List.mem_range'_1] at hp; rw [h _ _ (by omega) (by omega)]]
    · rfl

/-- A sum over the open runs of `lo .. hi` reads its function only on runs within `lo .. hi`. -/
theorem sumOpenRuns_congr {ones : List (Nat × Nat)} (hs : Sorted ones) {lo hi : Nat} {f f' : Nat × Nat → Msg}
    (hf : ∀ run : Nat × Nat, (∀ p, run.1 ≤ p → p < run.2 → lo ≤ p ∧ p < hi) → f run = f' run) :
    sumOpenRuns (lo, hi) ones f = sumOpenRuns (lo, hi) ones f' := by
  obtain ⟨h1, -⟩ := runs_rows hs lo hi
  refine List.foldl_ext _ _ _ fun acc run hrun => ?_
  rw [hf run.1 fun p hp1 hp2 => ?_]
  have hx : (p, run.2) ∈ runRows (runs (lo, hi) ones) :=
    List.mem_flatMap.mpr ⟨run, (List.mem_filter.mp hrun).1,
      List.mem_map.mpr ⟨p, List.mem_range'_1.mpr ⟨hp1, by omega⟩, rfl⟩⟩
  have := h1 ▸ List.mem_map_of_mem (f := Prod.fst) hx
  rw [List.mem_range'_1] at this
  omega

theorem toList_four {a : Array E} (h : a.size = 4) :
    a.toList = [a.getD 0 0, a.getD 1 0, a.getD 2 0, a.getD 3 0] := by
  obtain ⟨l⟩ := a
  have hl : l.length = 4 := h
  match l, hl with
  | [_, _, _, _], _ => rfl

theorem foldRowStaged_size (v : Array E) (r : E) (row : Nat) (b : Bool) :
    (LayerState.foldRowStaged v r row b).size = 4 := by
  unfold LayerState.foldRowStaged; split <;> simp

/-- The rows written run by run: element `i` is row `lo + i / 4`'s child `i % 4`. -/
theorem written_toList (v : Array E) (r : E) {identity : List (Nat × Nat)} (hs : Sorted identity) (lo hi : Nat) :
    (LayerState.rowsOfRuns (LayerState.foldRowStaged v r) (lo, hi) identity).toList =
      (List.range (4 * (hi - lo))).map fun i => (rowOut v r identity (lo + i / 4)).getD (i % 4) 0 := by
  rw [rowsOfRuns_flags _ hs, List.flatMap_congr (fun row _ => toList_four (foldRowStaged_size v r row _))]
  exact flatMap_rows4' (fun row c => (rowOut v r identity row).getD c 0) lo (hi - lo)

theorem append_zeros_getD (w : Array E) (n e : Nat) :
    (w ++ Array.replicate n 0).getD e 0 = if e < w.size then w.getD e 0 else 0 := by
  by_cases h : e < w.size
  · simp only [h, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_append_left h]
  · simp only [h, ↓reduceIte, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_append_right (by omega), Array.getElem?_replicate]
    split <;> rfl

/-- **The model's stage holds `stEl`**: the task's rows written run by run, zero past them. -/
theorem stage_stEl {values : Array E} {r : E} {identity : List (Nat × Nat)} (hs : Sorted identity)
    {pairs rows index e : Nat} (n : Nat) :
    (LayerState.rowsOfRuns (LayerState.foldRowStaged values r)
        (2 * (index * LayerState.pairsPerTask),
          min (2 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) rows) identity ++
        Array.replicate n 0).getD e 0 =
      stEl values r identity pairs rows index e := by
  have hw := written_toList values r hs (2 * (index * LayerState.pairsPerTask))
    (min (2 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) rows)
  have hsz := congrArg List.length hw
  rw [Array.length_toList, List.length_map, List.length_range] at hsz
  rw [append_zeros_getD, hsz, stEl]
  simp only [LayerState.pairsPerTask] at hw ⊢
  by_cases he : e < 4 * (min (2 * min (index * 16 + 16) pairs) rows - 32 * index)
  · have he' : e < 4 * (min (2 * min (index * 16 + 16) pairs) rows - 2 * (index * 16)) := by omega
    simp only [he, he', ↓reduceIte]
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hw, List.getElem?_map, List.getElem?_range he',
      Option.map_some, Option.getD_some, stageVal, show 2 * (index * 16) = 32 * index by omega]
  · have he' : ¬e < 4 * (min (2 * min (index * 16 + 16) pairs) rows - 2 * (index * 16)) := by omega
    simp only [he, he', ↓reduceIte]

/-- **The task's published rows** are the stage's first `4 (endRow - 2 first)` elements. -/
theorem famsRows {values : Array E} {r : E} {identity identityPairs : List (Nat × Nat)} (hs : Sorted identity)
    (eq : SplitEq) (pairs rows index : Nat) :
    (LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs index).1.toList =
      (List.range (4 * (min (2 * min (index * 16 + 16) pairs) rows - 32 * index))).map
        (stageVal values r identity index) := by
  have hw := written_toList values r hs (2 * (index * LayerState.pairsPerTask))
    (min (2 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) rows)
  simp only [LayerState.foldAndMessageTask]
  rw [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, Array.toList_append, hw,
    List.take_left' (by simp)]
  simp only [LayerState.pairsPerTask, show 2 * (index * 16) = 32 * index by omega]
  rfl

/-- **The message part's message is the task's**: `round_message_scalar`'s window over `famsV` is
`foldAndMessageTask`'s message. -/
theorem famsMsg {values : Array E} {r : E} {identity identityPairs : List (Nat × Nat)} (hs : Sorted identity)
    (hsp : Sorted identityPairs) (eq : SplitEq) (pairs rows index : Nat) :
    rmsWindow 16 pairs identityPairs eq (famsV values r identity pairs rows index) index =
      (LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs index).2 := by
  unfold rmsWindow LayerState.foldAndMessageTask
  refine sumOpenRuns_congr hsp fun run hrun => sumFrom_congr eq (lo := run.1) (fun p w h1 h2 => ?_) _ _ le_rfl
  obtain ⟨hp1, hp2⟩ := hrun p h1 h2
  have hp1' : 16 * index ≤ p := by rw [Nat.mul_comm]; exact hp1
  have hp2' : p < min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs := hp2
  have hlt : p - index * LayerState.pairsPerTask < 16 := by simp only [LayerState.pairsPerTask]; omega
  have e8 : 8 * (p - 16 * index) = 8 * (p - index * LayerState.pairsPerTask) := by
    simp only [LayerState.pairsPerTask]; omega
  congr 1
  funext c
  have hlo := famsV_get (values := values) (r := r) (identity := identity) (rows := rows) hp1' hp2'
    (c := c.1) (by omega)
  have hhi := famsV_get (values := values) (r := r) (identity := identity) (rows := rows) hp1' hp2'
    (c := 4 + c.1) (by omega)
  simp only [pairX, show c.1 < 4 ∨ 2 * p + 1 < rows from .inl c.2, ite_true,
    show ¬(4 + c.1 < 4) by omega, false_or] at hlo hhi
  simp only [LayerState.lines]
  rw [hlo, show 8 * p + 4 + c.1 = 8 * p + (4 + c.1) by omega, hhi, stage_stEl hs, stage_stEl hs, e8,
    show 8 * (p - index * LayerState.pairsPerTask) + (4 + c.1) = 8 * (p - index * LayerState.pairsPerTask) + 4 + c.1 by
      omega]

end

end ProverAsm.Bus.X64.Fams
