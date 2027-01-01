module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinBlksOf

/-!
# What the parts of `FinPre` share: `Still`, `Firm`, the bytes that a run reads

- `still_of`: `stillB Rc s l` gives `(finOf Rc s).Still q` for each byte of a region of `l`; `firm_of`: `firmB` gives `Firm`.
- `bytesRead_at`: the `n` bytes that `bytesRead` reads, where they are mapped, are `BytesAt`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb liveL)

public section

/-- A byte of a region of `l` is in no region of `t`, if `sepB l t`. -/
theorem sepQ {l t : List Blk} (h : sepB l t = true) {r : Blk} (hr : r ∈ l) {q : BitVec 64} (hq : InRange r.1 r.2 q) {u : Blk} (hu : u ∈ t) :
    ¬ InRange u.1 u.2 q := fun hx ↦ sepB_of h ⟨r, hr, hq⟩ ⟨u, hu, hx⟩

section
variable [Kraken.Labels] {Rc : Rec} {s : Stop}

theorem finOf_T : (finOf Rc s).T = s.threadCount := rfl

/-- **`stillB` gives `Still`** for each byte of a region of the list. -/
theorem still_of {l : List Blk} (h : stillB Rc s l = true) {r : Blk} (hr : r ∈ l) {q : BitVec 64} (hq : InRange r.1 r.2 q) : (finOf Rc s).Still q := by
  have hpos : 0 < r.2 := by
    unfold InRange at hq
    omega
  simp only [stillB, Bool.and_eq_true, List.all_eq_true] at h
  have hr' : r ∈ l.filter fun r ↦ decide (0 < r.2) := List.mem_filter.mpr ⟨hr, decide_eq_true hpos⟩
  obtain ⟨h1, h2⟩ := h
  have hm := h1 r hr'
  have hf := fits_of_mapped hm.1
  have sq : ∀ q', InRange r.1 r.2 q' → ∀ u, u ∈ runtimeGotRanges ++ scrR s ++ [stkR s, (it s, 1)] ++ (if 2 ≤ s.threadCount then poolRanges s ++ lateRanges Rc s else []) →
      ¬ InRange u.1 u.2 q' := fun q' hq' u hu ↦ sepQ h2 hr' hq' hu
  have sq0 := sq q hq
  have hmq : (s.data.dmem.get? q).isSome := isSome_of_mapped (mappedAt_of hm.1) hq
  refine ⟨by rw [finOf_d]; exact hmq, ⟨offOwn_of hm.2 hq, ?_, fun i hi hx ↦ ?_⟩, fun hx ↦ ?_, fun hx ↦ ?_, fun hT ↦ ?_⟩
  · refine gotApart_byte (rs := [r]) (fun p ⟨r0, hr0, hp⟩ ⟨u, hu, hpu⟩ ↦ ?_) ⟨r, List.mem_singleton_self _, hq⟩
    rw [List.mem_singleton.mp hr0] at hp
    exact sq p hp u (by simp [hu]) hpu
  · obtain ⟨u, hu, hux⟩ := inScratch_in (s := s) hx
    have m1 : (scratchCell (s.tbs i) scratchOff, scratchCellBytes) ∈ scrR s := List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have m2 : lineBlock (s.scratches.lines i) ∈ scrR s := List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have hu' : u = (scratchCell (s.tbs i) scratchOff, scratchCellBytes) ∨ u = lineBlock (s.scratches.lines i) := by simpa [scratchRanges] using hu
    have hm : u ∈ scrR s := by rcases hu' with rfl | rfl <;> assumption
    exact sq0 u (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))) hux
  · exact sq0 (stkR s) (by simp) hx
  · exact sq0 (it s, 1) (by simp) hx
  · rw [finOf_T] at hT
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [finOf_d] at hx
      obtain ⟨u, hu, hux⟩ := poolMem_in hf hx
      exact sq0 u (by simp [hT, hu]) hux
    · obtain ⟨u, hu, hux⟩ := lateMem_in hx
      exact sq0 u (by simp [hT, hu]) hux

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Fin
