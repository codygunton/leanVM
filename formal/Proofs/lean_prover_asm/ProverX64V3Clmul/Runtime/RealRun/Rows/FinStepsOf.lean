module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinPassOf

/-!
# `FinPre.steps`, from the checks of `stepsParts`

`steps_of`: if every part of `stepsParts Rc s` is true, `(finOf Rc s).FinSteps`. `B0` is the bytes of `steps`' block as the run has them (`bytesRead`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb liveL)

public section

/-- A nonempty region of the second list of `sepB` does not wrap around. -/
theorem sepB_nw_right {rs ts : List Blk} (h : sepB rs ts = true) {t : Blk} (ht : t ∈ ts) (hp : 0 < t.2) : NoWrap t.1 t.2 := by
  obtain ⟨i1, -⟩ := sepGo_of h
  have m : (t, false) ∈ ((rs.map (·, true) ++ ts.map (·, false)).filter fun x ↦ decide (0 < x.1.2)).mergeSort fun x y ↦ decide (x.1.1.toNat ≤ y.1.1.toNat) :=
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), decide_eq_true hp⟩)
  exact noWrap_of (i1 _ m).1

/-- The `n` bytes that `bytesRead` reads, where they are mapped, are there. -/
theorem bytesRead_at {s : Stop} {a : BitVec 64} {n : Nat} (hm : mappedAtB s a n = true) : BytesAt s.data.dmem a (bytesRead s a n) := by
  have hf := fits_of_mapped hm
  have mp := mappedAt_of hm
  intro i hi
  have hi' : i < n := by simpa [bytesRead] using hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mp i hi')
  have hb' := hb
  rw [Stop.dmem_data, toMem_get? hf] at hb'
  have e : ∀ p : BitVec 64, wordVal s p 1 = ((byteAt s.dataRegions p.toNat).getD 0).toNat := fun p ↦ by
    have := p.isLt
    simp [wordVal, Nat.mod_eq_of_lt this]
  rw [hb]
  simp only [bytesRead, List.getElem_map, List.getElem_range, e, hb', Option.getD_some, UInt8.ofNat_toNat]

section
variable [Kraken.Labels] {Rc : Rec} {s : Stop}

theorem mem_lineRanges {i : Nat} (hi : i < s.threadCount) : lineBlock (s.scratches.lines i) ∈ lineRanges s :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- **`stepsParts` gives `FinSteps`** of `finOf Rc s`. -/
theorem steps_of (h : ∀ p ∈ stepsParts Rc s, p.2 () = true) : (finOf Rc s).FinSteps := by
  simp only [stepsParts, List.forall_mem_cons, List.forall_mem_nil, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h5
  have hf : fits s.dataRegions = true := fits_of_mapped h1.1
  have msv := mappedAt_of h1.1
  have m584 := mappedAt_of h6
  have hnwcov : ∀ r ∈ passCov s (chunks s), 0 < r.2 → NoWrap r.1 r.2 := fun r hr hp ↦ sepB_nw_right h9 hr hp
  have hmo : ∀ j < L s, ∀ o, o + 8 ≤ 584 → Mapped s.data.dmem (out s j + BitVec.ofNat 64 o) 8 := fun j hj o ho ↦
    mapped_off2 (o := 584 * j) (o' := o) m584 (by omega)
  simp only [firmB, Bool.and_eq_true] at h8
  simp only [Bool.and_eq_true] at h10 h11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finOf_d]
    exact ⟨wordAt_wb hf (mapped_pre msv (by omega)), wordAt_wb hf (mapped_off (o := 8) (k := 8) msv (by omega)), wordAt_val hf (mapped_off (o := 16) (k := 8) msv (by omega)), h1.2⟩
  · exact (of_decide_eq_true h2).1
  · show BytesAt (finOf Rc s).d (h0 s).ptr (bytesRead s (h0 s).ptr (200 * len0 s))
    rw [finOf_d]
    by_cases h0z : len0 s = 0
    · intro i hi
      simp [bytesRead, h0z] at hi
    · exact bytesRead_at (by simpa [h0z] using h3)
  · simp [finOf, bytesRead]
  · simp only [finOf, bytesRead, List.length_map, List.length_range]
    exact (of_decide_eq_true h2).2
  · intro b hb
    have := List.all_eq_true.mp h4 b hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    refine ⟨List.contains_iff_mem.mp this.1, fun i hi he ↦ ?_⟩
    have hc : (lineRanges s).contains b = true := List.contains_iff_mem.mpr (by rw [he]; exact mem_lineRanges hi)
    exact Bool.noConfusion (hc.symm.trans this.2)
  · exact noWrap_of h5.1
  · exact h5.2
  · intro j hj
    rw [finOf_d]
    exact wordAt_wb hf (hmo j hj 568 (by omega))
  · intro j hj
    rw [finOf_d]
    exact wordAt_val hf (hmo j hj 576 (by omega))
  · intro j hj
    exact noWrap_of (List.all_eq_true.mp h7 (ln s j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  · intro j hj q hq
    have hmem : ln s j ∈ (List.range (L s)).map (ln s) := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    refine ⟨⟨still_of h8.1 hmem hq, fun ⟨u, hu, hux⟩ ↦ sepQ h8.2 hmem hq (List.mem_cons_of_mem _ hu) hux, fun hx ↦ sepQ h8.2 hmem hq (List.mem_cons_self ..) hx⟩, fun hP ↦ ?_⟩
    obtain ⟨u, hu, hux⟩ := passW_cover hnwcov hP
    exact sepQ h9 hmem hq hu hux
  · intro q hq
    have hmem : (sv s, 24) ∈ [(sv s, 24)] := List.mem_singleton_self _
    have hnw2 : ∀ r ∈ passCov s (chunks s), 0 < r.2 → NoWrap r.1 r.2 := fun r hr hp ↦ sepB_nw_right h10.2 (List.mem_append_left _ hr) hp
    refine ⟨still_of h10.1 hmem hq, fun hP ↦ ?_, fun ⟨u, hu, hux⟩ ↦ ?_⟩
    · obtain ⟨u, hu, hux⟩ := passW_cover hnw2 hP
      exact sepQ h10.2 hmem hq (List.mem_append_left _ hu) hux
    · exact sepQ h10.2 hmem hq (List.mem_append_right _ hu) hux
  · intro q ⟨u, hu, hux⟩
    have hnw2 : ∀ r ∈ passCov s (chunks s), 0 < r.2 → NoWrap r.1 r.2 := fun r hr hp ↦ sepB_nw_right h11.2 hr hp
    refine ⟨still_of h11.1 hu hux, fun hP ↦ ?_⟩
    obtain ⟨v, hv, hvx⟩ := passW_cover hnw2 hP
    exact sepQ h11.2 hu hux hv hvx

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Fin
