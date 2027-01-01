module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinRowsOf

/-!
# `FinPre.blks`, from the checks of `blksParts`

`blks_of`: if every part of `blksParts s` is true, `(finOf Rc s).FinBlks`. `Bs` is the list of the live blocks that hold the regions that `RowSet::append` reads (`needed`), without repeats (`nubB`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb liveL)

public section

/-- `nubB` keeps an element of its list. -/
theorem mem_nubB (l : List Blk) {x : Blk} (hx : x ∈ l) : x ∈ nubB l := by
  have key : ∀ (l : List Blk) (h : Std.HashSet (Nat × Nat)) (out : List Blk), (∀ k, h.contains k = true → ∃ y ∈ out, keyOf y = k) →
      (∀ y ∈ out, y ∈ (l.foldl (fun (p : Std.HashSet (Nat × Nat) × List Blk) b ↦ if p.1.contains (keyOf b) then p else (p.1.insert (keyOf b), b :: p.2)) (h, out)).2) ∧
        ∀ x ∈ l, ∃ y ∈ (l.foldl (fun (p : Std.HashSet (Nat × Nat) × List Blk) b ↦ if p.1.contains (keyOf b) then p else (p.1.insert (keyOf b), b :: p.2)) (h, out)).2, keyOf y = keyOf x := by
    intro l
    induction l with
    | nil => intro h out hi; exact ⟨fun y hy ↦ hy, fun x hx ↦ absurd hx List.not_mem_nil⟩
    | cons b l ih =>
      intro h out hi
      simp only [List.foldl_cons]
      by_cases hb : h.contains (keyOf b) = true
      · simp only [hb, ↓reduceIte]
        obtain ⟨y, hy, hk⟩ := hi _ hb
        obtain ⟨i1, i2⟩ := ih h out hi
        refine ⟨i1, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y, i1 y hy, hk⟩
        · exact i2 x hx
      · simp only [hb, ↓reduceIte, Bool.false_eq_true]
        have hi' : ∀ k, (h.insert (keyOf b)).contains k = true → ∃ y ∈ b :: out, keyOf y = k := fun k hk ↦ by
          rw [Std.HashSet.contains_insert] at hk
          simp only [Bool.or_eq_true, beq_iff_eq] at hk
          rcases hk with rfl | hk
          · exact ⟨b, List.mem_cons_self .., rfl⟩
          · obtain ⟨y, hy, e⟩ := hi k hk
            exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
        obtain ⟨i1, i2⟩ := ih _ _ hi'
        refine ⟨fun y hy ↦ i1 y (List.mem_cons_of_mem _ hy), fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x, i1 x (List.mem_cons_self ..), rfl⟩
        · exact i2 x hx
  have := (key l ∅ [] (fun k hk ↦ by simp at hk)).2 x hx
  obtain ⟨y, hy, e⟩ := this
  have : y = x := keyOf_inj e
  subst this
  unfold nubB
  exact List.mem_reverse.mpr hy

section
variable [Kraken.Labels] {Rc : Rec} {s : Stop}

/-- A region of `needed` that a live block holds is in a block of `Bs`. -/
theorem bs_of {cs : List Chunk} {r : Blk} (hr : r ∈ needed s cs) (hh : (holderOf s.liveArr r).isSome = true) :
    ∃ b ∈ Bs s cs, InBlock b r.1 r.2 := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨-, h1, h2⟩ := holderOf_of hb
  refine ⟨b, mem_nubB _ (List.mem_filterMap.mpr ⟨r, hr, hb⟩), h1, h2⟩

theorem finOf_A : (finOf Rc s).A = asrcOf s := rfl
theorem asrc_Bs : (asrcOf s).Bs = Bs s (chunks s) := by simp only [asrcOf]
theorem asrc_sfBlk (tb : Tbl) : (asrcOf s).sfBlk tb = sfBlk s tb := by simp only [ASrc.sfBlk, sfBlk, asrcOf]
theorem asrc_sfBlks : (asrcOf s).sfBlks = sfBlks s := by
  unfold ASrc.sfBlks sfBlks
  exact congrArg (fun f ↦ Tbl.all.flatMap f) (funext asrc_sfBlk)
theorem mem_sf {b : Blk} (hb : b ∈ (finOf Rc s).A.sfBlks ++ (finOf Rc s).A.Bs) : b ∈ sfBlks s ++ Bs s (chunks s) := by
  rw [finOf_A, asrc_sfBlks, asrc_Bs] at hb
  exact hb

/-- **`blksParts` gives `FinBlks`** of `finOf Rc s`. -/
theorem blks_of (h : ∀ p ∈ blksParts s, p.2 () = true) : (finOf Rc s).FinBlks := by
  simp only [blksParts, List.forall_mem_cons, List.forall_mem_nil, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  have hc := fun {tb : Tbl} {j c : Nat} (hj : j < L s) (hc : c < nc s tb j) ↦ chunk_mem hj hc
  have hneed1 : ∀ {tb : Tbl} {j : Nat}, j < L s → (cpA s tb j, 16) ∈ needed s (chunks s) := fun {tb j} hj ↦
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨tb, mem_all tb, rfl⟩⟩)
  have hneed2 : ∀ {tb : Tbl} {j c : Nat} (hj : j < L s) (hcc : c < nc s tb j) (r : Blk),
      r ∈ [(vec s tb j c + 8#64, 16), (wb s (vec s tb j c + 8#64), tb.kind.size * wordVal s (vec s tb j c + 16#64) 8), (seg s j, 4 * ol s j)] → r ∈ needed s (chunks s) :=
    fun {tb j c} hj hcc r hr ↦ List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, chunk_mem hj hcc, hr⟩)
  have hheld : ∀ (l : List Blk), (l.all fun r ↦ (holderOf s.liveArr r).isSome) = true → ∀ r ∈ l, (holderOf s.liveArr r).isSome = true := fun l hl r hr ↦ List.all_eq_true.mp hl r hr
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb i hi ↦ ?_, fun tb t hne b hb ↦ ?_, fun tb c hc ↦ ?_, fun tb c c' hc hc' hne ↦ ?_, fun b hb ↦ ?_,
    fun tb j hj ↦ ?_, fun tb j hj ↦ ?_, fun tb j hj ↦ ?_, fun tb j hj c hcc ↦ ?_, fun tb j hj c hcc ↦ ?_, fun tb j hj c hcc ↦ ?_⟩
  · have hb' := mem_sf (Rc := Rc) hb
    exact setOf_iff.mp (List.all_eq_true.mp h1 b hb')
  · have hb' := mem_sf (Rc := Rc) hb
    intro hx
    have := List.all_eq_true.mp h2 b hb'
    have h' : (setOf ((h0 s).block 200 ++ lineRanges s)).contains (keyOf b) = true := setOf_iff.mpr (List.mem_append_left _ hx)
    simp [h'] at this
  · have hb' := mem_sf (Rc := Rc) hb
    intro he
    have := List.all_eq_true.mp h2 b hb'
    have h' : (setOf ((h0 s).block 200 ++ lineRanges s)).contains (keyOf b) = true := setOf_iff.mpr (List.mem_append_right _ (by
      rw [he]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    simp [h'] at this
  · have hh := List.all_eq_true.mp (List.all_eq_true.mp h3 tb (mem_all tb)) t (mem_all t)
    rw [Bool.or_eq_true] at hh
    have hh := hh.resolve_left (by simpa using hne)
    rw [finOf_A, asrc_sfBlk] at hb
    intro hx
    rw [finOf_A, asrc_sfBlk] at hx
    have := List.all_eq_true.mp hh b hb
    have h' : (sfBlk s t).contains b = true := List.contains_iff_mem.mpr hx
    simp only [h', Bool.not_true, Bool.false_eq_true] at this
  · have hh := List.all_eq_true.mp h4 tb (mem_all tb)
    rw [Bool.and_eq_true] at hh
    have := List.all_eq_true.mp hh.2 (cp0 s tb c) (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
    exact of_decide_eq_true this
  · have hh := List.all_eq_true.mp h4 tb (mem_all tb)
    rw [Bool.and_eq_true] at hh
    have hnd := of_decide_eq_true hh.1
    exact fun he ↦ hne (List.inj_on_of_nodup_map hnd (List.mem_range.mpr hc) (List.mem_range.mpr hc') he)
  · rw [finOf_A, asrc_Bs] at hb
    intro hx
    rw [finOf_A, asrc_sfBlks] at hx
    have := List.all_eq_true.mp h5 b hb
    have h' : (setOf (sfBlks s)).contains (keyOf b) = true := setOf_iff.mpr hx
    simp [h'] at this
  · exact noWrap_of (List.all_eq_true.mp (List.all_eq_true.mp h6 tb (mem_all tb)) j (List.mem_range.mpr hj))
  · exact noWrap_of (List.all_eq_true.mp (List.all_eq_true.mp h7 tb (mem_all tb)) j (List.mem_range.mpr hj))
  · have hr : (cpA s tb j, 16) ∈ (List.range (L s)).flatMap fun j ↦ Tbl.all.map fun tb ↦ (cpA s tb j, 16) :=
      List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨tb, mem_all tb, rfl⟩⟩
    obtain ⟨b, hb, hin⟩ := bs_of (hneed1 hj) (hheld _ h8 _ hr)
    exact ⟨b, by rw [finOf_A, asrc_Bs]; exact hb, hin⟩
  · have hr : (vec s tb j c + 8#64, 16) ∈ (chunks s).map fun c ↦ (c.ent, 16) := List.mem_map.mpr ⟨_, chunk_mem hj hcc, rfl⟩
    obtain ⟨b, hb, hin⟩ := bs_of (hneed2 hj hcc _ (List.mem_cons_self ..)) (hheld _ h9 _ hr)
    exact ⟨b, by rw [finOf_A, asrc_Bs]; exact hb, hin⟩
  · have hr : (wb s (vec s tb j c + 8#64), tb.kind.size * wordVal s (vec s tb j c + 16#64) 8) ∈ (chunks s).map Chunk.rowsR := List.mem_map.mpr ⟨_, chunk_mem hj hcc, rfl⟩
    obtain ⟨b, hb, hin⟩ := bs_of (hneed2 hj hcc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (hheld _ h10 _ hr)
    exact ⟨b, by rw [finOf_A, asrc_Bs]; exact hb, hin⟩
  · have hr : (seg s j, 4 * ol s j) ∈ (chunks s).map fun c ↦ (seg s c.j, 4 * ol s c.j) := List.mem_map.mpr ⟨_, chunk_mem hj hcc, rfl⟩
    obtain ⟨b, hb, hin⟩ := bs_of (hneed2 hj hcc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (hheld _ h11 _ hr)
    exact ⟨b, by rw [finOf_A, asrc_Bs]; exact hb, hin⟩

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Fin
