module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinStackOf

/-!
# `FinPre.rows`, from the checks of `rowsParts`

`rows_of`: if every part of `rowsParts s` is true, `(finOf Rc s).FinRows`. The ghosts are `finOf`'s: `A = asrcOf s`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb)

public section

theorem mem_all (tb : Tbl) : tb ∈ Tbl.all := by cases tb <;> simp [Tbl.all]

theorem add8_8 (v : BitVec 64) : v + 8#64 + 8#64 = v + 16#64 := by bv_omega

theorem wordAt_wb {s : Stop} (hf : fits s.dataRegions = true) {a : BitVec 64} (hm : Mapped s.data.dmem a 8) :
    WordAt s.data.dmem a 8 (wb s a).toNat := wordBV hf hm

theorem mapped_off {d : DataMem} {a : BitVec 64} {n o k : Nat} (h : Mapped d a n) (hk : o + k ≤ n) : Mapped d (a + BitVec.ofNat 64 o) k := mapped_sub h hk

theorem mapped_off2 {d : DataMem} {a : BitVec 64} {n o o' k : Nat} (h : Mapped d a n) (hk : o + o' + k ≤ n) :
    Mapped d (a + BitVec.ofNat 64 o + BitVec.ofNat 64 o') k :=
  mapped_sub (mapped_sub (k := o' + k) h (by omega) : Mapped d (off a o) (o' + k)) (by omega)

section
variable [Kraken.Labels] {Rc : Rec} {s : Stop}

theorem chunk_mem {tb : Tbl} {j c : Nat} (hj : j < L s) (hc : c < nc s tb j) :
    (⟨tb, j, vec s tb j c + 8#64, wb s (vec s tb j c + 8#64), wordVal s (vec s tb j c + 16#64) 8⟩ : Chunk) ∈ chunks s := by
  unfold chunks
  refine List.mem_flatMap.mpr ⟨tb, mem_all tb, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩⟩
  unfold chunksOfOut
  exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩

theorem add_ofNat (a : BitVec 64) (x y : Nat) : a + BitVec.ofNat 64 (x + y) = a + BitVec.ofNat 64 x + BitVec.ofNat 64 y := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem mapped_off3 {d : DataMem} {a : BitVec 64} {n o o' o'' k : Nat} (h : Mapped d a n) (hk : o + o' + o'' + k ≤ n) :
    Mapped d (a + BitVec.ofNat 64 o + BitVec.ofNat 64 o' + BitVec.ofNat 64 o'') k :=
  mapped_sub (mapped_off2 (k := o'' + k) h (by omega) : Mapped d (a + BitVec.ofNat 64 o + BitVec.ofNat 64 o') (o'' + k)) (by omega)

theorem rowsBefore_zero (Q : ProverX64V3Clmul.Trace.Append.Parts) (p : Nat) : Q.rowsBefore p 0 = ((List.range p).map Q.partRows).sum :=
  rfl

/-- **`rowsParts` gives `FinRows`** of `finOf Rc s`. -/
theorem rows_of (h : ∀ p ∈ rowsParts s, p.2 () = true) : (finOf Rc s).FinRows := by
  simp only [rowsParts, List.forall_mem_cons, List.forall_mem_nil, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  simp only [Bool.and_eq_true] at h1
  have hf : fits s.dataRegions = true := fits_of_mapped h1.2
  have m192 := mappedAt_of h1.2
  have m584 := mappedAt_of h4
  have hA8 : ∀ tb : Tbl, Mapped s.data.dmem (hA s tb) 8 := fun tb ↦ by
    have := tb.H_le
    exact mapped_off m192 (by omega)
  have hA16 : ∀ tb : Tbl, Mapped s.data.dmem (hA s tb + 8#64) 8 := fun tb ↦ by
    have := tb.H_le
    exact mapped_off2 m192 (by omega)
  have hA24 : ∀ tb : Tbl, Mapped s.data.dmem (hA s tb + 16#64) 8 := fun tb ↦ by
    have := tb.H_le
    exact mapped_off2 m192 (by omega)
  have hA32 : ∀ tb : Tbl, Mapped s.data.dmem (hA s tb + 24#64) 8 := fun tb ↦ by
    have := tb.H_le
    exact mapped_off2 m192 (by omega)
  have mo : ∀ j < L s, ∀ o, o + 8 ≤ 584 → Mapped s.data.dmem (out s j + BitVec.ofNat 64 o) 8 := fun j hj o ho ↦
    mapped_off2 (o := 584 * j) (o' := o) m584 (by omega)
  have mc : ∀ tb : Tbl, ∀ j < L s, ∀ o k, o + k ≤ 24 → Mapped s.data.dmem (out s j + 48#64 + BitVec.ofNat 64 (tb.H + o)) k := fun tb j hj o k ho ↦ by
    have := tb.H_le
    exact mapped_off3 (o := 584 * j) (o' := 48) (o'' := tb.H + o) m584 (by omega)
  have hv : ∀ {tb j c}, j < L s → c < nc s tb j → Mapped s.data.dmem (vec s tb j c + 8#64) 16 := fun {tb j c} hj hc ↦ by
    have := List.all_eq_true.mp h5 _ (chunk_mem (tb := tb) hj hc)
    exact mappedAt_of this
  refine ⟨noWrap_of h1.1, fun tb ↦ ?_, fun tb ↦ ?_, fun tb ↦ ?_, fun tb ↦ ?_, fun tb ↦ ?_, fun tb ↦ ?_, fun tb c hc ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
    fun tb j hj ↦ ?_, fun tb j hj ↦ ?_, fun tb j hj c hc ↦ ?_, fun tb j hj c hc ↦ ?_, fun tb ↦ ?_, fun tb ↦ ?_⟩
  · exact ⟨wordAt_wb hf (hA8 tb), wordAt_wb hf (hA16 tb)⟩
  · exact wordAt_val hf (hA24 tb)
  · rw [add_ofNat]
    exact wordAt_val hf (hA32 tb)
  · exact (of_decide_eq_true (List.all_eq_true.mp h2 tb (mem_all tb))).1
  · exact (of_decide_eq_true (List.all_eq_true.mp h2 tb (mem_all tb))).2.1
  · exact (of_decide_eq_true (List.all_eq_true.mp h2 tb (mem_all tb))).2.2
  · exact wordAt_wb hf (mappedAt_of (List.all_eq_true.mp (List.all_eq_true.mp h3 tb (mem_all tb)) c (List.mem_range.mpr hc)))
  · exact wordAt_wb hf (mo j hj 32 (by omega))
  · exact wordAt_val hf (mo j hj 40 (by omega))
  · exact wordAt_wb hf (mc tb j hj 8 8 (by omega))
  · show WordAt s.data.dmem (out s j + 48#64 + BitVec.ofNat 64 (tb.H + 16)) 8 (nc s tb j)
    rw [show tb.H + 16 = (tb.H + 8) + 8 by omega, add_ofNat]
    exact wordAt_val hf (mapped_off (mc tb j hj 8 16 (by omega)) (by omega))
  · have : Mapped s.data.dmem (vec s tb j c + 16#64) 8 := by
      have := mapped_off (o := 8) (k := 8) (hv hj hc) (by omega)
      rwa [show vec s tb j c + 8#64 + BitVec.ofNat 64 8 = vec s tb j c + 16#64 from add8_8 _] at this
    exact wordAt_val hf this
  · exact wordAt_wb hf (mapped_pre (hv hj hc) (by omega))
  · exact of_decide_eq_true (List.all_eq_true.mp h6 tb (mem_all tb))
  · have := of_decide_eq_true (List.all_eq_true.mp h7 tb (mem_all tb))
    rw [rowsBefore_zero]
    exact this

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Fin
