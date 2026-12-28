module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Facts

/-!
# The segment worker: `retain`'s model

The facts about the seeds' table and the own cells that the `retain` loops' steps and the
`Prediction::own` call use:

- `items_eq`: a table's `items` is its count of full buckets (`Rep`);
- `retainTo_full`: `retain` after every full bucket is `RawTable.retain`;
- `retain_nil`: `retain` leaves a table with no full bucket unchanged;
- `F1_eq`: the own cells after a full pass are the segment's start's (`segInit`'s), the seeds'
  keys distinct.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open ProverAsm.Model.Execute (Mem Cell WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SharedGPowTable predArgs foldHash low segInit
  segMachine)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun

public section

/-! ## The table -/

section
variable {K V : Type} {t : RawTable K V}

/-- **A table's `items` is its count of full buckets.** -/
theorem items_eq [DecidableEq K] {hash : K → Nat} {m : K → Option V} (hr : t.Rep hash m) :
    t.items = t.fullList.length :=
  hr.items

/-- A full bucket of a table is in its list of full buckets. -/
theorem mem_fullList {i : Nat} (hi : i ≤ t.mask) (hf : t.Full i) : i ∈ t.fullList := by
  simp only [RawTable.fullList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨by omega, hf⟩

/-- A bucket in the list of full buckets is one, below the mask. -/
theorem of_mem_fullList {i : Nat} (h : i ∈ t.fullList) : i ≤ t.mask ∧ t.Full i := by
  simp only [RawTable.fullList, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact ⟨by omega, h.2⟩

/-- **`retain` leaves a table with no full bucket unchanged.** -/
theorem retain_nil (h : t.fullList = []) (p : K → V → Bool) : t.retain p = t := by
  unfold RawTable.retain
  rw [h]
  rfl

/-- **A table with no items has no full bucket.** -/
theorem fullList_nil [DecidableEq K] {hash : K → Nat} {m : K → Option V} (hr : t.Rep hash m)
    (h0 : t.items = 0) : t.fullList = [] :=
  List.eq_nil_of_length_eq_zero ((items_eq hr).symm.trans h0)

end

/-- **`retain` after every full bucket** is `RawTable.retain`. -/
theorem retainTo_full (t0 : RawTable Nat Cell) :
    retainTo t0 t0.fullList.length = t0.retain keepSeed := by
  unfold retainTo RawTable.retain
  rw [List.take_length]
  rfl

/-! ## The own cells -/

/-- The cells after writing each argument at or above `LOW`, keys distinct: the argument's at its
key, memory's elsewhere. -/
theorem fold_cells {T : Type} :
    ∀ (L : List (Nat × Cell)) (m : Mem T), (L.map Prod.fst).Nodup → ∀ k,
      (L.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).cells k =
        match L.find? (·.1 == k) with
        | some x => if low ≤ k then x.2 else m.cells k
        | none => m.cells k
  | [], _, _, _ => rfl
  | x :: L, m, hnd, k => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, fold_cells L _ hnd.2 k]
    by_cases hx : x.1 = k
    · have hn : L.find? (·.1 == k) = none := List.find?_eq_none.mpr fun y hy he ↦
        hnd.1 (hx ▸ (beq_iff_eq.mp he) ▸ List.mem_map_of_mem hy)
      rw [hn, List.find?_cons_of_pos (by simp [hx])]
      subst hx
      by_cases hl : low ≤ x.1 <;> simp [hl, Mem.setCell]
    · have hc : (if low ≤ x.1 then m.setCell x.1 x.2 else m).cells k = m.cells k := by
        split
        · show (if k = x.1 then x.2 else m.cells k) = _
          split
          · exact absurd ‹k = x.1› fun h ↦ hx h.symm
          · rfl
        · rfl
      rw [List.find?_cons_of_neg (by simpa using hx), hc]

section
variable {T : Type} [Kraken.Labels] {c : Call T}

/-- The keys of segment `cc`'s seeds are distinct. -/
theorem args_nodup (he : c.Entry) (cc : Nat) :
    ((predArgs c.p (c.ka cc)).map Prod.fst).Nodup := by
  have : (predArgs c.p (c.ka cc)).map Prod.fst =
      (c.p.args.map (·.1)).map ((c.p.start (c.ka cc)).fp + ·) := by
    simp [predArgs, Function.comp_def]
  rw [this]
  exact he.nodup.map fun _ _ h ↦ Nat.add_left_cancel h

variable [GPowTable T] [SharedGPowTable T]

omit [Kraken.Labels] in
/-- Segment `cc`'s start's memory: the run's, its seeds at or above `LOW` in place but for the first
segment. -/
theorem x0_mem (cc : Nat) : (c.x0 cc).1.1 = if cc = 0 then c.s.1 else
    (predArgs c.p (c.ka cc)).foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) c.s.1 :=
  rfl

/-- **The own cells after a full pass of `retain` are the segment's start's**: the seeds at or
above `LOW` in place but the first segment's, memory's elsewhere. -/
theorem F1_eq (he : c.Entry) {cc : Nat} {t0 : RawTable Nat Cell}
    (hr : t0.Rep foldHash (c.args0 cc)) : c.F1 cc t0 = (c.x0 cc).1.1.cells := by
  funext k
  rw [x0_mem]
  simp only [Call.F1, retCells, List.take_length]
  by_cases h0 : cc = 0
  · simp [h0]
  simp only [h0, ite_false]
  rw [fold_cells _ _ (args_nodup he cc) k]
  have hmap : c.args0 cc k = ((predArgs c.p (c.ka cc)).find? (·.1 == k)).map (·.2) := rfl
  generalize hL : (predArgs c.p (c.ka cc)).find? (·.1 == k) = fx at hmap ⊢
  by_cases hk : low ≤ k
  · rcases fx with _ | x
    · -- no seed at `k`: no full bucket holds it
      have hn : t0.fullList.find? (fun i ↦ t0.key i == k && decide (low ≤ k)) = none :=
        List.find?_eq_none.mpr fun i hi hik ↦ by
          obtain ⟨hil, hfl⟩ := of_mem_fullList hi
          have := hr.full i hil hfl
          simp only [Bool.and_eq_true, beq_iff_eq] at hik
          rw [hik.1, hmap] at this
          cases this
      rw [hn]
    · have hm : c.args0 cc k = some x.2 := hmap
      obtain ⟨n, -, j, -, hfj, hkj, -⟩ := hr.reach k x.2 hm
      have hil : (t0.probeAt (foldHash k) n + j) &&& t0.mask ≤ t0.mask := Nat.and_le_right
      rcases hfd : t0.fullList.find? (fun i ↦ t0.key i == k && decide (low ≤ k)) with _ | i'
      · exact absurd (List.find?_eq_none.mp hfd _ (mem_fullList hil hfj)) (by simp [hkj, hk])
      · have hik' := List.find?_some hfd
        simp only [Bool.and_eq_true, beq_iff_eq] at hik'
        obtain ⟨hil', hfl'⟩ := of_mem_fullList (List.mem_of_find?_eq_some hfd)
        have hv := hr.full i' hil' hfl'
        rw [hik'.1, hm, Option.some.injEq] at hv
        simp only [hk, ite_true]
        exact hv.symm
  · have hn : t0.fullList.find? (fun i ↦ t0.key i == k && decide (low ≤ k)) = none :=
      List.find?_eq_none.mpr fun i _ hik ↦ by simp [hk] at hik
    rw [hn]
    rcases fx <;> simp [hk]

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
