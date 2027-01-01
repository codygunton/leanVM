module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.StartState
public import ProverX64V3Clmul.Runtime.RealRun.BlocksOf
public import ProverX64V3Clmul.Runtime.RealRun.BuildArgsOf
public import ProverAsm.Commit.X64.Keep.KeepTls
public import ProverAsm.Commit.X64.Keep.ImageSource

/-!
# The checks of `KeepTls.it`, `KeepTls.indexByte`, `ImageSource.link` and `ImageSource.run` give their premises (C5.04)

The ghosts are those of `StartState.lean`: `σ := s.σP R`, `T := s.threadCount`, `pool := s.pool`, `wp := s.workers`, `cell := s.workerIdCell`, `sc := s.scratches`, `m := s.data`, `S := oodStack`.
Each check is the list of parts that `partsAt` takes, with `fits s.dataRegions`; a lemma takes both.

- `startByte_of`: `startByteParts` gives `StartByte` of every byte of its region; `keepTlsIt_of`, `keepTlsIndexByte_of`: `KeepTls.it`, `KeepTls.indexByte`.
- `tlsIndexAt_of`: `tlsIndexAtB` gives `TlsIndexAt`.
- `linkOff_of`, `runOff_of`: `LinkOff` and `RunOff` of a region; `imageAt_of`, `imageKept_of`: `ImageSource.link`, `ImageSource.run`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep
open ProverAsm.Statement.TranscriptTier (panicCountAddr)

public section

/-! ## Regions -/

theorem inRange_mono {a p : BitVec 64} {n n' : Nat} (h : n ≤ n') (hp : InRange a n p) : InRange a n' p := by
  unfold InRange at *
  omega

theorem inRange_self {a : BitVec 64} {n : Nat} (h : 0 < n) : InRange a n a := by
  unfold InRange
  rw [BitVec.sub_self, BitVec.toNat_zero]
  exact h

theorem inRegions_of_mem {r : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} {q : BitVec 64} (hr : r ∈ l) (h : InRange r.1 r.2 q) : InRegions l q := ⟨r, hr, h⟩

theorem inRegions_sub {l l' : List (BitVec 64 × Nat)} {q : BitVec 64} (hs : ∀ x ∈ l, x ∈ l') (h : InRegions l q) : InRegions l' q :=
  let ⟨x, hx, hq⟩ := h
  ⟨x, hs x hx, hq⟩

/-- A region `r` that the check `sepB [r] ts` holds off has no byte in a region of `ts`. -/
theorem sepB1 {r : BitVec 64 × Nat} {ts : List (BitVec 64 × Nat)} (h : sepB [r] ts = true) {q : BitVec 64} (hq : InRange r.1 r.2 q) {t : BitVec 64 × Nat} (ht : t ∈ ts) :
    ¬ InRange t.1 t.2 q := fun hq' ↦ sepB_of h (inRegions_of_mem (List.mem_singleton_self _) hq) (inRegions_of_mem ht hq')

/-- `sepB [r] ts` on a list that holds the regions `l`. -/
theorem sepB1' {r : BitVec 64 × Nat} {ts l : List (BitVec 64 × Nat)} (h : sepB [r] ts = true) {q : BitVec 64} (hq : InRange r.1 r.2 q) (hs : ∀ x ∈ l, x ∈ ts) :
    ¬ InRegions l q := fun hx ↦ sepB_of h (inRegions_of_mem (List.mem_singleton_self _) hq) (inRegions_sub hs hx)

theorem tlsIndexAt_of {s : Stop} {a : BitVec 64} (h : tlsIndexAtB s a = true) : TlsIndexAt s.data.dmem a := by
  simp only [tlsIndexAtB, Bool.and_eq_true] at h
  exact ⟨mappedAt_of h.1.1, noWrap_of h.1.2, wordAt_of h.2⟩

/-! ## `StartByte` -/

section
variable [h : Host] {R : Rec} {s : Stop}

/-- A byte that a dispatch reads, or that a pool thread uses, is in `poolBytesR`. -/
theorem poolBytes_in (hf : fits s.dataRegions = true) {q : BitVec 64}
    (hq : DispatchReads s.pool s.workers s.threadCount s.workerIdCell s.data.dmem q ∨ WorkerMem (s.σP R) s.workers s.threadCount s.tbs s.data.dmem q) :
    InRegions (poolBytesR R s) q := by
  simp only [poolBytesR, inRegions_append]
  rcases hq with (hq | hq | hq | hq | hq) | hq
  · exact .inl (.inl (.inl (poolMem_in hf hq)))
  · exact .inl (.inl (.inr (dispatchStatics_in (.inl hq))))
  · exact .inl (.inl (.inr (dispatchStatics_in (.inr (.inl hq)))))
  · exact .inl (.inl (.inr (dispatchStatics_in (.inr (.inr hq)))))
  · exact .inl (.inr (panic_in hq))
  · exact .inr (workerMem_in hf hq)

/-- **`startByteParts` gives `StartByte`** of each byte of the region. -/
theorem startByte_of (hf : fits s.dataRegions = true) {r : Blk} (hp : (startByteParts h R s r).all (·.2) = true) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    StartByte oodStack (s.σP R) s.threadCount s.pool s.workers s.workerIdCell s.scratches s.data q := by
  simp only [startByteParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine ⟨isSome_of_mapped (mappedAt_of h1) hq, ⟨fun hx ↦ ?_, offOwn_of h3 hq, fun hx ↦ ?_, ?_, fun hx ↦ ?_⟩, ?_, fun hx ↦ ?_⟩
  · refine sepB1 h2 hq (t := stkR s) (List.mem_cons_self ..) ?_
    rw [scratch, Stop.rsp_data] at hx
    exact inRange_mono (Nat.le_add_right _ _) hx
  · exact sepB1' h2 hq (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hx
  · rintro (hx | ⟨hT, hx⟩)
    · rw [Bool.or_eq_true, decide_eq_true_eq] at h4
      exact sepB1' (h4.resolve_left (by have := hx.1; omega)) hq (fun x hx ↦ List.mem_append_left _ hx) (poolMem_in hf hx)
    · rw [Bool.or_eq_true, decide_eq_true_eq] at h4
      exact sepB1' (h4.resolve_left (by omega)) hq (fun x hx ↦ List.mem_append_right _ hx) (lateMem_in hx)
  · refine sepB1 h2 hq (t := fragR s) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
    unfold Fragment.InFrag Fragment.fragBase at hx
    rw [Stop.rsp_data] at hx
    exact hx
  · exact ProverAsm.Commit.X64.Keep.gotApart_byte (gotApart_of h5) hq
  · exact sepB1' h6 hq (fun x hx ↦ hx) (poolBytes_in hf hx)

/-- **`KeepTls.it`**: `IN_TASK`'s byte, `sc.tbs 0 + addrOf inTaskDtpoffLabel`. -/
theorem keepTlsIt_of (hf : fits s.dataRegions = true) (hp : (startByteParts h R s (inTaskByte h s)).all (·.2) = true) :
    StartByte oodStack (s.σP R) s.threadCount s.pool s.workers s.workerIdCell s.scratches s.data (s.scratches.tbs 0 + addrOf inTaskDtpoffLabel) :=
  startByte_of hf hp (inRange_self (show 0 < 1 from Nat.one_pos))

/-- **`KeepTls.indexByte`**: the 16 bytes of `IN_TASK`'s `tls_index` are such bytes, and none is `IN_TASK`'s. -/
theorem keepTlsIndexByte_of (hf : fits s.dataRegions = true)
    (hp : ((startByteParts h R s (addrOf inTaskTlsIndexLabel, 16)) ++ [("not IN_TASK", sepB [(addrOf inTaskTlsIndexLabel, 16)] [inTaskByte h s])]).all (·.2) = true) :
    ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q →
      StartByte oodStack (s.σP R) s.threadCount s.pool s.workers s.workerIdCell s.scratches s.data q ∧ q ≠ s.scratches.tbs 0 + addrOf inTaskDtpoffLabel := by
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
  intro q hq
  refine ⟨startByte_of hf hp.1 hq, fun he ↦ ?_⟩
  refine sepB1 hp.2 hq (t := inTaskByte h s) (List.mem_singleton_self _) ?_
  rw [he]
  exact inRange_self (show 0 < 1 from Nat.one_pos)

end

/-! ## `ImageSource.link` -/

section
variable [Kraken.Labels] {s : Stop}

theorem linkOff_of {r : Blk} (hl : linkOff r = true) : LinkOff r := by
  simp only [linkOff, Bool.and_eq_true] at hl
  exact ⟨gotApart_of hl.1, fun q hq hx ↦ sepB_of hl.2 (inRegions_of_mem (List.mem_singleton_self _) hq) hx⟩

omit [Kraken.Labels] in
/-- The pairs that `sharedPairs` lists are those that are not apart. -/
theorem pairs_apart {l : List (String × Blk)}
    (h : (l.zipIdx.flatMap fun (a, i) ↦ (l.drop (i + 1)).filterMap fun b ↦
      if apartB a.2.1 a.2.2 b.2.1 b.2.2 then none else some (s!"apart: {a.1} and {b.1} share bytes", false)).all (·.2) = true) :
    l.Pairwise fun a b ↦ Apart a.2.1 a.2.2 b.2.1 b.2.2 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  by_contra hn
  have hna : apartB l[i].2.1 l[i].2.2 l[j].2.1 l[j].2.2 = false := by
    by_contra hb
    exact hn (apart_of (by simpa using hb))
  have hmem : (s!"apart: {l[i].1} and {l[j].1} share bytes", false) ∈ (l.zipIdx.flatMap fun (a, i) ↦ (l.drop (i + 1)).filterMap fun b ↦
      if apartB a.2.1 a.2.2 b.2.1 b.2.2 then none else some (s!"apart: {a.1} and {b.1} share bytes", false)) := by
    rw [List.mem_flatMap]
    refine ⟨(l[i], i), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), ?_⟩
    rw [List.mem_filterMap]
    refine ⟨l[j], ?_, by simp [hna]⟩
    have hd : j - (i + 1) < (l.drop (i + 1)).length := by simp only [List.length_drop]; omega
    refine List.mem_iff_getElem.mpr ⟨j - (i + 1), hd, ?_⟩
    simp only [List.getElem_drop]
    congr 1
    omega
  exact absurd (List.all_eq_true.mp h _ hmem) (by simp)

theorem sharedPairs_apart (h : sharedPairs.all (·.2) = true) :
    (tableRegions absorbTables ++ [claimOnceSlot]).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have := pairs_apart (l := absorbTables.map (fun t ↦ (t.1, tabR t)) ++ [(claimOnceVtableLabel, slotR)]) h
  have e : tableRegions absorbTables ++ [claimOnceSlot] =
      (absorbTables.map (fun t ↦ (t.1, tabR t)) ++ [(claimOnceVtableLabel, slotR)]).map Prod.snd := by
    simp only [tableRegions, List.map_append, List.map_map, List.map_cons, List.map_nil]
    rfl
  rw [e, List.pairwise_map]
  exact this

theorem runJt_of (hf : fits s.dataRegions = true) (hr : runJtB s = true) : RunClosureJtAt s.data.dmem := by
  simp only [runJtB, Bool.and_eq_true] at hr
  refine ⟨noWrap_of hr.1, fun i hi ↦ ?_⟩
  have key := List.all_eq_true.mp hr.2
  have hi : i < 4 := hi
  interval_cases i
  · have := key (".LRunClosure0_20", 0) (by decide)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨_, wordAt_val hf (mappedAt_of this.1), this.2⟩
  · have := key (".LRunClosure0_56", 1) (by decide)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨_, wordAt_val hf (mappedAt_of this.1), this.2⟩
  · have := key (".LRunClosure0_55", 2) (by decide)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨_, wordAt_val hf (mappedAt_of this.1), this.2⟩
  · have := key (".LRunClosure0_20", 3) (by decide)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨_, wordAt_val hf (mappedAt_of this.1), this.2⟩

/-- **`ImageSource.link`**: the linked file's part, for `T = s.threadCount` threads. -/
theorem imageAt_of (hf : fits s.dataRegions = true) (hp : (imageAtParts s).all (·.2) = true) : ImageAt s.threadCount s.data.dmem := by
  simp only [imageAtParts, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨h1, h2⟩, hsp⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  refine ⟨fun t ht hl ↦ ?_, linkOff_of h2, sharedPairs_apart hsp, fun q hq ↦ sepB_of h3 (inRegions_of_mem (List.mem_singleton_self _) hq),
    fun r hr q hq ↦ sepB_of h4 (inRegions_of_mem hr hq), noWrap_of h5.1, fun q hq ↦ sepB_of h5.2 (inRegions_of_mem (List.mem_singleton_self _) hq),
    fun hT ↦ ?_, tlsIndexAt_of h7, linkOff_of h8, runJt_of hf h9, linkOff_of h10, ?_⟩
  · have hm : t ∈ readTabs := List.mem_filter.mpr ⟨ht, decide_eq_true hl⟩
    have := List.all_eq_true.mp h1 t hm
    simp only [tableDataB, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨⟨bytes_of this.1.1.1, this.1.1.2⟩, noWrap_of this.1.2, linkOff_of this.2⟩
  · rw [Bool.or_eq_true, decide_eq_true_eq] at h6
    simp only [Bool.and_eq_true] at h6
    have := h6.resolve_left (by omega)
    exact ⟨mappedAt_of this.1, gotApart_of this.2⟩
  · exact (of_decide_eq_true h11 : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)

end

/-! ## `ImageSource.run` -/

section
variable [h : Host] {R : Rec} {s : Stop}

theorem runOff_of {r : Blk} (hr : runOff R s r = true) : RunOff oodStack (s.σP R) s.threadCount s.scratches s.data r := by
  simp only [runOff, Bool.and_eq_true] at hr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hr
  refine ⟨fun q hq ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, fun q hq ↦ ⟨offOwn_of h2 hq, fun b hb hx ↦ ?_⟩, fun q hq i hi hx ↦ ?_⟩
  · rw [scratch, Stop.rsp_data] at hx
    exact sepB1 h1 hq (t := stkR s) (List.mem_append_left _ (List.mem_cons_self ..)) (inRange_mono (Nat.le_add_right _ _) hx)
  · unfold Fragment.InFrag Fragment.fragBase at hx
    rw [Stop.rsp_data] at hx
    exact sepB1 h1 hq (t := fragR s) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hx
  · exact sepB1 h3 hq (t := b) hb hx
  · unfold TlsByte at hx
    rcases hx with hx | hx
    · exact sepB1 h1 hq (t := (scratchCell (s.tbs i) scratchOff, scratchCellBytes))
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))) hx
    · obtain ⟨x, hx1, hx2⟩ := threadWord_in hx
      exact sepB1 h1 hq (t := x) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hx1⟩)) hx2

/-- **`ImageSource.run`**: the run's part. -/
theorem imageKept_of (hp : (imageKeptParts h R s).all (·.2) = true) : ImageKept oodStack (s.σP R) s.threadCount s.workerIdCell s.scratches s.data := by
  simp only [imageKeptParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hp
  have hit : InRange (inTaskByte h s).1 (inTaskByte h s).2 (s.scratches.tbs 0 + addrOf inTaskDtpoffLabel) := inRange_self (show 0 < 1 from Nat.one_pos)
  refine ⟨fun t ht hl ↦ runOff_of (List.all_eq_true.mp h1 t (List.mem_filter.mpr ⟨ht, decide_eq_true hl⟩)), runOff_of h2, fun hT ↦ ?_,
    fun hT q hq hx ↦ ?_, runOff_of h5, runOff_of h6, (of_decide_eq_true h7 : BitVec.ofNat 64 s.scratches.off = addrOf scratchDtpoffLabel), fun n ↦ ⟨fun hn v hv hx ↦ ?_, fun t ht hx ↦ ?_⟩,
    fun hx ↦ sepB1 h9 hit (t := scratchIdxR) (List.mem_cons_self ..) hx, fun hx ↦ sepB1 h9 hit (t := runJtR) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hx,
    fun hx ↦ sepB_of h10 (inRegions_of_mem (List.mem_singleton_self _) hit) hx⟩
  · rw [Bool.or_eq_true, decide_eq_true_eq] at h3
    exact runOff_of (h3.resolve_left (by omega))
  · rw [Bool.or_eq_true, decide_eq_true_eq] at h4
    exact sepB1 (h4.resolve_left (by omega)) hq (t := (s.workerIdCell, 8)) (List.mem_singleton_self _) hx
  · exact sepB1 h8 hit (t := (addrOf v.1 + BitVec.ofNat 64 vtableCall, 8)) (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)) hx
  · exact sepB1 h8 hit (t := (addrOf t.1, t.2.length)) (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) hx

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Start
