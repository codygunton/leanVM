module

public import ProverX64V3Clmul.Execute.SegRun.Worker.GroupMask
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainModel

/-!
# The segment worker: the `retain` loops' iterator, in the model

What the loops' steps use about `retainTo` and the full buckets' list, apart from the machine:

- `fullList_sorted`, `get_filter_lt`, `take_filter_lt`, `filter_lt_succ`: the full buckets in
  increasing order; the `v`-th is the one with `v` full buckets below it;
- `retainTo_zero`, `retainTo_succ`, `retainTo_rep`: `retain` after `v` full buckets, one more, and
  that it still represents a map, its keys, values and mask `t0`'s;
- `retainTo_ctrl`: a bucket not yet visited keeps `t0`'s control byte;
- `retainTo_items_pos`: a table with a full bucket left to visit has an item;
- `retCells_keep`, `retCells_copy`: the own cells after one more bucket.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open ProverAsm.Model.Execute (Cell)

open ProverAsm.Model.Segments (foldHash low)

open ProverAsm.Runtime.HashTable (RawTable)

open ProverX64V3Clmul.Execute.SegRun

public section

/-! ## Sorted lists -/

section

variable {L : List Nat}

/-- **The first elements of a sorted list, as many as are below `x`, are those below `x`.** -/
theorem take_filter_lt (hs : L.Pairwise (· < ·)) (x : Nat) :
    L.take (L.filter (· < x)).length = L.filter (· < x) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.pairwise_cons] at hs
    by_cases h : a < x
    · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons,
        ih hs.2]
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_eq_nil_iff.mpr fun y hy ↦ by
        have := hs.1 y hy; simp only [decide_eq_true_eq]; omega]
      rfl

end

/-! ## The full buckets -/

variable {t0 : RawTable Nat Cell}

/-- The full buckets in increasing order. -/
theorem fullList_sorted : t0.fullList.Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := t0.mask + 1)).filter _

theorem fullList_nodup : t0.fullList.Nodup := (List.nodup_range).filter _

/-- **The `v`-th full bucket**: the full bucket `i` with `v` full buckets below it. -/
theorem fullList_get {v i : Nat} (hv : v = (t0.fullList.filter (· < i)).length) (hi : i ≤ t0.mask)
    (hf : t0.Full i) : t0.fullList[v]? = some i := by
  rw [hv]
  exact get_filter_lt fullList_sorted (mem_fullList hi hf)

/-! ## `retainTo` -/

/-- The `v`-th element of a list without duplicates is not among its first `v`. -/
theorem not_mem_take_get {L : List Nat} (hnd : L.Nodup) {v i : Nat} (h : L[v]? = some i) :
    i ∉ L.take v := fun ht ↦ by
  have hd : i ∈ L.drop v := List.mem_of_getElem? (l := L.drop v) (i := 0) (by rw [List.getElem?_drop, Nat.add_zero]; exact h)
  rw [← List.take_append_drop v L, List.nodup_append] at hnd
  exact hnd.2.2 i ht i hd rfl

end

end ProverX64V3Clmul.Execute.SegRun.Worker
