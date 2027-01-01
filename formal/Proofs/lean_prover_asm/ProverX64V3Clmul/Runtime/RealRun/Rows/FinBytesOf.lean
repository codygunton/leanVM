module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinStepsOf
public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinPcOf

/-!
# `FinPre.bytes`, from the checks of `bytesParts`

`bytes_of`: if every part of `bytesParts Rc s` is true, `(finOf Rc s).FinBytes`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb liveL staticsR tlsR vtSlot)

public section

section
variable [Kraken.Labels] {Rc : Rec} {s : Stop}

/-- **`firmB` gives `Firm`** for each byte of a region of the list. -/
theorem firm_of {l : List Blk} (h : firmB Rc s l = true) {r : Blk} (hr : r ∈ l) {q : BitVec 64} (hq : InRange r.1 r.2 q) : (finOf Rc s).Firm q := by
  simp only [firmB, Bool.and_eq_true] at h
  exact ⟨still_of h.1 hr hq, fun ⟨u, hu, hux⟩ ↦ sepQ h.2 hr hq (List.mem_cons_of_mem _ hu) hux, fun hx ↦ sepQ h.2 hr hq (List.mem_cons_self ..) hx⟩

/-- A byte of a region that is `Firm` and that `passCov` does not hold is not `PassW`. -/
theorem firm_pass {l : List Blk} (hf : firmB Rc s l = true) (hs : sepB l (passCov s (chunks s)) = true) {r : Blk} (hr : r ∈ l) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : (finOf Rc s).Firm q ∧ ¬ (finOf Rc s).PassW q := by
  refine ⟨firm_of hf hr hq, fun hP ↦ ?_⟩
  obtain ⟨u, hu, hux⟩ := passW_cover (fun r hr hp ↦ sepB_nw_right hs hr hp) hP
  exact sepQ hs hr hq hu hux

theorem tlsld_eq : inTaskTlsld = inTaskTlsIndexLabel := rfl

/-- **`bytesParts` gives `FinBytes`** of `finOf Rc s`. -/
theorem bytes_of (h : ∀ p ∈ bytesParts Rc s, p.2 () = true) : (finOf Rc s).FinBytes := by
  simp only [bytesParts, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, and_true] at h
  obtain ⟨hA, hsrc, hpc1, hpc2, hpc3, hnl, hha, hvt, hxt, -⟩ := h
  have hR : ∀ x ∈ readsOf s, firmB Rc s x.2 = true ∧ sepB x.2 (passCov s (chunks s)) = true := fun x hx ↦
    ⟨hA _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_self ..⟩), hA _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)⟩
  have hF : ∀ x ∈ readsOf s, ∀ r ∈ x.2, ∀ q, InRange r.1 r.2 q → (finOf Rc s).Firm q ∧ ¬ (finOf Rc s).PassW q := fun x hx r hr q hq ↦
    firm_pass (hR x hx).1 (hR x hx).2 hr hq
  have G : ∀ (k : Nat) (hk : k < (readsOf s).length) (r : Blk), r ∈ ((readsOf s)[k]).2 → ∀ q, InRange r.1 r.2 q → (finOf Rc s).Firm q ∧ ¬ (finOf Rc s).PassW q :=
    fun k hk r hr q hq ↦ hF _ (List.getElem_mem hk) r hr q hq
  have hlen : (readsOf s).length = 8 := rfl
  have tl : (addrOf inTaskTlsld, 16) = tlsR := rfl
  have mvt : ∀ tb : Tbl, vtSlot tb ∈ Tbl.all.map vtSlot := fun tb ↦ List.mem_map.mpr ⟨tb, mem_all tb, rfl⟩
  have mst : ∀ {q : BitVec 64}, Statics q → ∃ r ∈ staticsR, InRange r.1 r.2 q := fun {q} hq ↦ by
    rcases hq with hq | hq | hq
    · exact ⟨_, List.mem_cons_self .., hq⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hq with h1 | ⟨tb, c, hc, h2⟩ | ⟨tb, h3⟩ | h4 | h5 | h6 | ⟨tb, j, hj, c, hcc, h7⟩ | h8
    · exact G 0 (by omega) (rows s, 192) (List.mem_singleton_self _) q h1
    · exact G 1 (by omega) _ (List.mem_flatMap.mpr ⟨tb, mem_all tb, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩) q h2
    · exact G 2 (by omega) (vtSlot tb) (mvt tb) q h3
    · exact G 3 (by omega) tlsR (List.mem_singleton_self _) q h4
    · obtain ⟨r, hr, hq⟩ := mst h5
      exact G 4 (by omega) r hr q hq
    · exact G 5 (by omega) (s.workerIdCell, 8) (List.mem_singleton_self _) q h6
    · exact G 6 (by omega) _ (List.mem_map.mpr ⟨_, chunk_mem hj hcc, rfl⟩) q h7
    · exact G 7 (by omega) (base s, 584 * L s) (List.mem_singleton_self _) q h8
  · intro q ⟨tb, j, hj, c, hcc, hq⟩
    have hm : ∀ r, r ∈ [(⟨tb, j, vec s tb j c + 8#64, wb s (vec s tb j c + 8#64), wordVal s (vec s tb j c + 16#64) 8⟩ : Chunk).rowsR,
        (seg s j, 4 * ol s j)] → r ∈ (chunks s).flatMap fun c ↦ [c.rowsR, (seg s c.j, 4 * ol s c.j)] := fun r hr ↦
      List.mem_flatMap.mpr ⟨_, chunk_mem hj hcc, hr⟩
    rcases hq with hq | hq
    · exact firm_of hsrc (hm _ (List.mem_cons_self ..)) hq
    · exact firm_of hsrc (hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hq
  · intro tb j hj c hc i hi b hb
    exact pcKeep_chunk hpc1 hpc2 hpc3 (chunk_mem hj hc) hi hb
  · intro q hq ⟨b, hb, hbq⟩
    have hq' : ∃ r ∈ [(rows s, 192), (it s, 1), (s.workerIdCell, 8), tlsR] ++ Tbl.all.map vtSlot ++ staticsR, InRange r.1 r.2 q := by
      rcases hq with h1 | ⟨tb, h3⟩ | h5 | h6 | h7 | h8
      · exact ⟨(rows s, 192), by simp, h1⟩
      · exact ⟨vtSlot tb, List.mem_append_left _ (List.mem_append_right _ (mvt tb)), h3⟩
      · obtain ⟨r, hr, hq⟩ := mst h5
        exact ⟨r, List.mem_append_right _ hr, hq⟩
      · exact ⟨(it s, 1), by simp, h6⟩
      · exact ⟨(s.workerIdCell, 8), by simp, h7⟩
      · exact ⟨tlsR, by simp, h8⟩
    obtain ⟨r, hr, hrq⟩ := hq'
    exact sepQ hnl hr hrq hb hbq
  · intro q hq
    have hmem : (rows s, 192) ∈ [(rows s, 192)] := List.mem_singleton_self _
    have mv : ∀ {r : Blk}, r ∈ [(s.workerIdCell, 8), tlsR] ++ Tbl.all.map vtSlot ++ staticsR → InRange r.1 r.2 q → False := fun hr hu ↦ sepQ hha hmem hq hr hu
    refine ⟨fun ⟨tb, hx⟩ ↦ mv (List.mem_append_left _ (List.mem_append_right _ (mvt tb))) hx, fun hS ↦ ?_,
      fun hc ↦ mv (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))) hc,
      fun ht ↦ mv (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ht⟩
    obtain ⟨r, hr, hq'⟩ := mst hS
    exact mv (List.mem_append_right _ hr) hq'
  · intro tb
    have := List.all_eq_true.mp hvt tb (mem_all tb)
    simp only [Bool.and_eq_true] at this
    rw [finOf_d]
    exact wordAt_of this.1
  · intro tb
    have := List.all_eq_true.mp hvt tb (mem_all tb)
    simp only [Bool.and_eq_true] at this
    exact noWrap_of this.2
  · simp only [Bool.and_eq_true] at hxt
    exact noWrap_of hxt.1
  · simp only [Bool.and_eq_true] at hxt
    rw [finOf_d]
    exact wordAt_of hxt.2

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Fin
