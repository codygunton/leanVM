module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.ImageSourceOf
public import ProverX64V3Clmul.Runtime.RealRun.BuildPreOf
public import ProverAsm.Commit.X64.Ood.Entry.Lend
public import ProverAsm.Commit.X64.Ood.Entry.FromDrop
public import ProverAsm.Contract.Bus.LayoutMove

/-!
# The checks of the parts of `At2656`, `GPowTablesAt`, `TablesApart`, `OffStack`, `RegionsApart` and `LayoutAt` give their premises (C5.01)

The ghosts are those of `StartState.lean` (`σ := s.σP R`, `T := s.threadCount`, `pool := s.pool`, `wp := s.workers`, `cell := s.workerIdCell`, `sc := s.scratches`, `m := s.data`, `S := oodStack`); `bs` is the trace's
blocks `traceBlocks m.dmem (frameAt m 536)`; `msg` is any list of as many words as `1840(%rsp)` says, `iv` and `pi` are the bytes at their addresses (`digestAt`, `piDigestAt`), `p`, `len`, `w` the words at 1976, 1984, 472.
Each lemma takes `fits s.dataRegions` and the parts that its `partsAt` takes.

`layoutStill_of` is the premise over all later states: the check says of the stop what the text needs of a later state (`Still`: the layout's heap blocks are mapped, none of the runtime's, none of the trace's, off the stack and the frame);
what no run can show is any later state itself, and it is not asked: the lemma is for all of them.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (LendOff LateIn Still lateReads)
open ProverAsm.Contract.Layout (TraceAt traceBlocks TablesApart)
open ProverAsm.Contract.Transcript (piBytes ivAddr piWords)
open ProverAsm.Statement.Build.X64 (GPowTablesAt GPowTablesMem gPowTablesLabel gPowBlocks)
open LeanVM.Parameters
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (wordBytes)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

public section

/-! ## Numbers from the checks of many regions -/

/-- Two regions of `sepB`, neither empty, are apart as numbers. -/
theorem sepB_apart {rs ts : List (BitVec 64 × Nat)} (h : sepB rs ts = true) {r t : BitVec 64 × Nat} (hr : r ∈ rs) (ht : t ∈ ts) (hr0 : 0 < r.2) (ht0 : 0 < t.2) :
    Apart r.1 r.2 t.1 t.2 := by
  obtain ⟨i1, i2⟩ := sepGo_of h
  have mem : ∀ {b : BitVec 64 × Nat} {t : Bool}, (b, t) ∈ rs.map (·, true) ++ ts.map (·, false) → 0 < b.2 →
      (b, t) ∈ ((rs.map (·, true) ++ ts.map (·, false)).filter fun x ↦ decide (0 < x.1.2)).mergeSort fun x y ↦ decide (x.1.1.toNat ≤ y.1.1.toNat) := fun hb hq ↦
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨hb, decide_eq_true hq⟩)
  have m1 := mem (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) hr0
  have m2 := mem (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) ht0
  exact i2 _ m1 _ m2 rfl rfl

/-- Regions of `sepSelfB`, none empty, are pairwise apart as numbers. -/
theorem sepSelfB_apart {rs : List (BitVec 64 × Nat)} (h : sepSelfB rs = true) (hpos : ∀ r ∈ rs, 0 < r.2) : rs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  obtain ⟨i1, i2⟩ := sepSelfGo_of h
  have key := i2.imp (S := fun a b : BitVec 64 × Nat ↦ Apart a.1 a.2 b.1 b.2) fun {a b} hab ↦ Or.inl hab
  have p := ((List.mergeSort_perm _ _).pairwise_iff (R := fun a b : BitVec 64 × Nat ↦ Apart a.1 a.2 b.1 b.2) fun h ↦ Or.symm h).mp key
  rwa [List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hpos x hx)] at p

/-! ## The trace -/

section
variable [Kraken.Labels] {R : Rec} {s : Stop}

/-- **`At2656.trace`**. -/
theorem at2656Trace_of (hf : fits s.dataRegions = true) (hp : (traceParts s).all (·.2) = true) :
    ∃ tr bc n, TraceAt s.data.dmem (frameAt s.data 536) tr bc n := by
  simp only [traceParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [tableRowsAt, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h1
  obtain ⟨v1, v2⟩ := vec32_of h2
  have hz : (Array.ofFn (n := usizeOf s (off (off (s.frameAt 536) 192) 16)) fun i ↦ u32Of s (off (vecPtr s (off (s.frameAt 536) 192)) (4 * i))).size =
      usizeOf s (off (off (s.frameAt 536) 192) 16) := Array.size_ofFn
  refine ⟨traceOf s (s.frameAt 536), Array.ofFn (n := usizeOf s (off (off (s.frameAt 536) 192) 16)) fun i ↦ u32Of s (off (vecPtr s (off (s.frameAt 536) 192)) (4 * i)),
    usizeOf s (off (s.frameAt 536) 216), rows_of (xrow_val hf) r1, rows_of (xrow_val hf) r2, rows_of (srow_val hf) r3, rows_of (drow_val hf) r4, rows_of (jrow_val hf) r5,
    rows_of (krow_val hf) r6, ⟨vecPtr s (off (s.frameAt 536) 192), by rw [hz]; exact v1, fun i hi ↦ ?_⟩, usizeAt_val hf (mappedAt_of h3)⟩
  rw [hz] at hi
  have e2 : (Array.ofFn (n := usizeOf s (off (off (s.frameAt 536) 192) 16)) fun i ↦ u32Of s (off (vecPtr s (off (s.frameAt 536) 192)) (4 * i)))[i]'(by rw [hz]; exact hi) =
      u32Of s (off (vecPtr s (off (s.frameAt 536) 192)) (4 * i)) := Array.getElem_ofFn _
  rw [e2]
  exact u32_val hf v2 (show 4 * i + 4 ≤ 4 * usizeOf s (off (off (s.frameAt 536) 192) 16) by omega)

/-- **`At2656.regions`**. -/
theorem at2656Regions_of (hf : fits s.dataRegions = true) (hp : (regionsParts R s).all (·.2) = true) :
    Regions (s.σP R) s.data oodStack ((frameAt s.data 536, 224) :: traceBlocks s.data.dmem (frameAt s.data 536)) := by
  simp only [regionsParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  rw [trace_eq hf]
  have hpos : ∀ r ∈ traceRegions s, 0 < r.2 := fun r hr ↦ of_decide_eq_true (List.all_eq_true.mp h5 r hr)
  refine ⟨fun r hr ↦ ⟨⟨noWrap_of (List.all_eq_true.mp h3 r hr), ?_⟩, offOwn_add (List.all_eq_true.mp h1 r hr), fun l hl i hi hx ↦ ?_⟩, sepSelfB_apart h4 hpos⟩
  · rw [Stop.rsp_data]
    exact sepB_apart h2 hr (List.mem_cons_self ..) (hpos r hr) (Nat.add_pos_right _ (by decide))
  · exact sepB_of h2 (inRegions_of_mem hr hx) (inRegions_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)) (inRange_add (by omega) hi))

end

/-! ## The lent blocks -/

section
variable [h : Host] {R : Rec} {s : Stop}

/-- **`At2656.lend`**, for any message of as many words as `1840(%rsp)` says. -/
theorem at2656Lend_of {msg : List K} (hf : fits s.dataRegions = true) (hp : (lendParts h R s).all (·.2) = true) (hm : msg.length = s.frameWord 1840) :
    LendOff (s.σP R) oodStack s.threadCount s.pool s.workers s.workerIdCell s.scratches msg (traceBlocks s.data.dmem (frameAt s.data 536)) s.data := by
  simp only [lendParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  rw [trace_eq hf]
  have e1 : (ProverAsm.Statement.Commit.X64.proveCommitLoc.msg s.data, 8 * msg.length) = commitMsg s := by
    rw [hm]
    simp only [proveCommitLoc, commitMsg, frameWord_eq hf]
  refine ⟨fun b hb ↦ setOf_iff.mp (List.all_eq_true.mp h1 b hb), fun q hq hx ↦ sepB_of h2 hq hx, fun q hq hx ↦ ?_, fun hT q hq hx ↦ ?_, fun q hq hx ↦ ?_, fun q hq hx ↦ sepB_of h6 hq ⟨_, List.mem_singleton_self _, hx⟩⟩
  · have hx' : InRegions (poolBytesR R s) q := poolBytes_in (R := R) hf hx
    exact sepB_of h3 hq hx'
  · rw [Bool.or_eq_true, decide_eq_true_eq] at h4
    exact sepB_of (h4.resolve_left (by omega)) hq (threadRo_inRegions hx)
  · have hx' : InRegions (commitMsg s :: inTaskByte h s :: slotR :: (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8) :: (commitRo ++ oodRoAreas h s)) q := by
      rw [← e1]
      exact hx
    exact sepB_of h5 hq hx'

end

section
variable [Kraken.Labels] {R : Rec} {s : Stop}

/-! ## What the code from 2656 to 3267 reads -/

/-- The 32 bytes at `a`, as a digest. -/
def digestAt (s : Stop) (a : BitVec 64) : Digest256 :=
  ⟨#[UInt64.ofNat (wordVal s (off a 0) 8), UInt64.ofNat (wordVal s (off a 8) 8), UInt64.ofNat (wordVal s (off a 16) 8), UInt64.ofNat (wordVal s (off a 24) 8)], rfl⟩

/-- The public input's digest: words 0, 1, 3 and 4 of the 48 bytes at `w`; words 2 and 5 are zero (checked). -/
def piDigestAt (s : Stop) (w : BitVec 64) : Digest256 :=
  ⟨#[UInt64.ofNat (wordVal s (off w 0) 8), UInt64.ofNat (wordVal s (off w 8) 8), UInt64.ofNat (wordVal s (off w 24) 8), UInt64.ofNat (wordVal s (off w 32) 8)], rfl⟩

omit [Kraken.Labels] in
theorem wordsBytes_of {d : DataMem} : ∀ (ws : List UInt64) (a : BitVec 64),
    (∀ j (h : j < ws.length), BytesAt d (a + BitVec.ofNat 64 (8 * j)) (wordBytes ws[j])) → BytesAt d a (ws.flatMap wordBytes)
  | [], _, _ => fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | w :: ws, a, h => by
    have hl : (wordBytes w).length = 8 := by simp [wordBytes]
    have ih := wordsBytes_of ws (a + 8#64) fun j hj ↦ by
      have := h (j + 1) (by simpa using hj)
      rwa [show a + BitVec.ofNat 64 (8 * (j + 1)) = a + 8#64 + BitVec.ofNat 64 (8 * j) by rw [Nat.mul_add, BitVec.ofNat_add]; bv_omega] at this
    intro i hi
    rw [List.flatMap_cons] at hi
    simp only [List.flatMap_cons]
    by_cases h8 : i < 8
    · have := h 0 (by simp) i (by simpa [hl] using h8)
      rw [List.getElem_append_left (by omega)]
      simpa using this
    · have := ih (i - 8) (by simp only [List.length_append, hl] at hi; omega)
      rw [List.getElem_append_right (by omega)]
      rw [show a + 8#64 + BitVec.ofNat 64 (i - 8) = a + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 2; omega] at this
      simpa only [hl] using this

theorem word_bytes (hf : fits s.dataRegions = true) {a : BitVec 64} {n : Nat} (hm : Mapped s.data.dmem a n) {o : Nat} (ho : o + 8 ≤ n) :
    BytesAt s.data.dmem (off a o) (wordBytes (UInt64.ofNat (wordVal s (off a o) 8))) := (usizeAt_val hf (mapped_sub hm ho)).2

theorem digestAt_bytes (hf : fits s.dataRegions = true) {a : BitVec 64} (hm : Mapped s.data.dmem a 32) :
    BytesAt s.data.dmem a (LeanVM.Protocol.KeccakHash.digestBytes (digestAt s a)) := by
  unfold LeanVM.Protocol.KeccakHash.digestBytes
  refine wordsBytes_of _ a fun j hj ↦ ?_
  have hj4 : j < 4 := by simpa [digestAt] using hj
  match j, hj4 with
  | 0, _ => exact word_bytes hf hm (o := 0) (by omega)
  | 1, _ => exact word_bytes hf hm (o := 8) (by omega)
  | 2, _ => exact word_bytes hf hm (o := 16) (by omega)
  | 3, _ => exact word_bytes hf hm (o := 24) (by omega)
  | j + 4, h => exact absurd h (by omega)

theorem piBytes_at (hf : fits s.dataRegions = true) {w : BitVec 64} (hm : Mapped s.data.dmem w 48) (h2 : wordVal s (off w 16) 8 = 0) (h5 : wordVal s (off w 40) 8 = 0) :
    BytesAt s.data.dmem w (piBytes (piDigestAt s w)) := by
  unfold piBytes
  refine wordsBytes_of _ w fun j hj ↦ ?_
  have hj6 : j < 6 := by simpa [piWords] using hj
  have wb : ∀ o, o + 8 ≤ 48 → BytesAt s.data.dmem (off w o) (wordBytes (UInt64.ofNat (wordVal s (off w o) 8))) := fun o ho ↦ word_bytes hf hm ho
  match j, hj6 with
  | 0, _ => exact wb 0 (by omega)
  | 1, _ => exact wb 8 (by omega)
  | 2, _ => have := wb 16 (by omega); rw [h2] at this; exact this
  | 3, _ => exact wb 24 (by omega)
  | 4, _ => exact wb 32 (by omega)
  | 5, _ => have := wb 40 (by omega); rw [h5] at this; exact this
  | j + 6, h => exact absurd h (by omega)

/-- **`At2656.late`**. -/
theorem at2656Late_of (hf : fits s.dataRegions = true) (hp : (lateParts R s).all (·.2) = true) :
    LateIn oodStack (s.σP R) (traceBlocks s.data.dmem (frameAt s.data 536)) (digestAt s (ivAddr s.data)) (piDigestAt s (BitVec.ofNat 64 (s.frameWord 472)))
      (BitVec.ofNat 64 (s.frameWord 1976)) (s.frameWord 1984) (BitVec.ofNat 64 (s.frameWord 472)) s.data := by
  simp only [lateParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨f1, f2⟩, ⟨⟨i1, i2⟩, i3⟩, ⟨⟨c1, c2⟩, c3⟩, iv, ⟨pi1, pi2, pi3⟩, na, o1, o2, o3⟩ := hp
  rw [trace_eq hf]
  have hfr := mappedAt_of f2
  have wp : ∀ k, k + 8 ≤ 2888 → WordAt s.data.dmem (frameAt s.data k) 8 (BitVec.ofNat 64 (s.frameWord k)).toNat := fun k hk ↦
    ⟨mapped_sub hfr hk, by rw [wordOf_data hf, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (wordVal_lt hf _)).symm⟩
  have e1 : ivAddr s.data = off (s.reg .rbp) 184 := by unfold ivAddr; rw [Stop.reg_data]
  have hivm := mappedAt_of iv
  refine ⟨⟨by rw [Stop.rsp_data]; exact noWrap_of f1, hfr, wp 1976 (by omega), wordAt_val hf (mapped_sub hfr (o := 1984) (k := 8) (by omega)), wp 472 (by omega),
      noWrap_of i1, mappedAt_of i2, apart_of i3, fun c hc ↦ ?_, c3⟩, ?_, ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, fun q hq ↦ ?_⟩
  · have hc' : c ∈ sizeC := hc
    have hcm : ((Kraken.label! c.1).toBitVec, c.2.length) ∈ sizeC.map (fun c ↦ ((Kraken.label! c.1).toBitVec, c.2.length)) := List.mem_map.mpr ⟨c, hc', rfl⟩
    simp only [regionsApartB, Bool.and_eq_true, List.all_eq_true] at c2
    exact ⟨bytes_of (List.all_eq_true.mp c1 c hc'), noWrap_of (c2.1 _ (List.mem_append_left _ hcm)), apart_of (c2.2 _ hcm _ (List.mem_singleton_self _))⟩
  · rw [e1]; exact digestAt_bytes hf hivm
  · exact piBytes_at hf (mappedAt_of pi1) pi2 pi3
  · have hr' : r ∈ [(off (s.reg .rbp) 184, 32), (BitVec.ofNat 64 (s.frameWord 472), 48)] := by rw [← e1]; exact hr
    simp only [regionsApartB, Bool.and_eq_true, List.all_eq_true] at na
    exact noWrap_of (na.1 r (List.mem_append_left _ hr'))
  · have hr' : r ∈ [(off (s.reg .rbp) 184, 32), (BitVec.ofNat 64 (s.frameWord 472), 48)] := by rw [← e1]; exact hr
    simp only [regionsApartB, Bool.and_eq_true, List.all_eq_true] at na
    exact apart_of (na.2 r hr' _ (List.mem_singleton_self _))
  · refine ⟨offOwn_all o1 hq, fun hx ↦ sepB_of o2 hq hx, fun hx ↦ sepB_of o3 hq ⟨stkR s, List.mem_singleton_self _, ?_⟩⟩
    rwa [scratchRet, Stop.rsp_data] at hx

/-! ## `TABLES` -/

/-- **`GPowTablesAt.forall`**. -/
theorem gPowTablesForall_of (hp : (powTablesOwnParts R s).all (·.2) = true) : ∀ i < 56, ¬ (s.σP R).own (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
  simp only [powTablesOwnParts, List.all_cons, List.all_nil, Bool.and_true] at hp
  exact offOwn_add hp

/-- **`GPowTablesAt.GPowTablesMem`**. -/
theorem gPowTablesMem_of (hp : (tablesMemParts R s).all (·.2) = true) : GPowTablesMem (· ∈ (s.σP R).live) s.data.dmem := by
  simp only [tablesMemParts, List.all_cons, List.all_nil, Bool.and_true, tablesMemB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with hp | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact (gPowTables_of hp).1.2
  · exact ⟨mappedAt_of h1, noWrap_of h2, h3, .inl (wordAt_of h4)⟩

/-- **`TablesApart.array`**. -/
theorem tablesArray_of (hf : fits s.dataRegions = true) (hp : (tablesArrayParts s).all (·.2) = true) :
    ∀ b ∈ gPowBlocks s.data.dmem, b ≠ (s.workers, workerBytes * s.threadCount) := by
  simp only [tablesArrayParts, List.all_cons, List.all_nil, Bool.and_true] at hp
  intro b hb he
  rw [powers_eq hf] at hb
  subst he
  simp [List.contains_iff_mem, hb] at hp

/-- **`TablesApart.line`**. -/
theorem tablesLine_of (hf : fits s.dataRegions = true) (hp : (tablesLineParts s).all (·.2) = true) :
    ∀ b ∈ gPowBlocks s.data.dmem, ∀ i < s.threadCount, b ≠ lineBlock (s.scratches.lines i) := by
  simp only [tablesLineParts, List.all_cons, List.all_nil, Bool.and_true] at hp
  intro b hb i hi he
  rw [powers_eq hf] at hb
  have := List.all_eq_true.mp hp i (List.mem_range.mpr hi)
  subst he
  simp [List.contains_iff_mem, hb] at this

/-- **`TablesApart.freed`**. -/
theorem tablesFreed_of (hf : fits s.dataRegions = true) (hp : (tablesFreedParts s).all (·.2) = true) :
    ∀ b ∈ gPowBlocks s.data.dmem, b ∉ traceBlocks s.data.dmem (frameAt s.data 536) := by
  simp only [tablesFreedParts, List.all_cons, List.all_nil, Bool.and_true] at hp
  intro b hb hx
  rw [powers_eq hf] at hb
  rw [trace_eq hf] at hx
  have := List.all_eq_true.mp hp b hb
  simp at this
  exact this hx

/-- **`TablesApart.stack`**. -/
theorem tablesStack_of (hf : fits s.dataRegions = true) (hp : (tablesStackParts s).all (·.2) = true) :
    ∀ q, InRegions (gPowBlocks s.data.dmem) q → ¬ scratchRet s.data oodStack q := by
  simp only [tablesStackParts, List.all_cons, List.all_nil, Bool.and_true] at hp
  intro q hq hx
  rw [powers_eq hf] at hq
  exact sepB_of hp hq ⟨stkR s, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at hx⟩

/-- **`OffStack.NoWrap`** of `TABLES`. -/
theorem tablesNoWrap_of (hp : (tablesNoWrapParts).all (·.2) = true) : NoWrap (addrOf gPowTablesLabel) 56 := by
  simp only [tablesNoWrapParts, List.all_cons, List.all_nil, Bool.and_true] at hp
  exact noWrap_of hp

/-- **`OffStack.Apart`** of `TABLES`. -/
theorem tablesOffStack_of (hp : (tablesOffStackParts s).all (·.2) = true) :
    Apart (addrOf gPowTablesLabel) 56 (rspOf s.data - BitVec.ofNat 64 oodStack) (oodStack + 8) := by
  simp only [tablesOffStackParts, List.all_cons, List.all_nil, Bool.and_true] at hp
  exact (offStackRange_of hp).2

/-- **`RegionsApart`** of `TABLES`, the frame and the trace's blocks. -/
theorem tablesRegionsApart_of (hf : fits s.dataRegions = true) (hp : (tablesRegionsApartParts s).all (·.2) = true) :
    RegionsApart [(addrOf gPowTablesLabel, 56)] ((rspOf s.data, 2888) :: traceBlocks s.data.dmem (frameAt s.data 536)) := by
  simp only [tablesRegionsApartParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [trace_eq hf]
  intro p hp hx
  obtain ⟨r, hr, hr'⟩ := hx
  rcases List.mem_cons.mp hr with rfl | hr
  · exact regionsApart_of h1 p hp ⟨_, List.mem_singleton_self _, hr'⟩
  · exact sepB_of h2 hp ⟨r, hr, hr'⟩

/-! ## The layout -/

/-- A check by a match on an `Option`: the value is some `L`, and the part for it holds. Generic, so that the kernel never unfolds `layoutOf`. -/
theorem match_parts {α : Type} (o : Option α) (f : α → List (String × Bool)) (g : List (String × Bool))
    (h : (optParts o f g).all (·.2) = true) (hg : g.all (·.2) = false) : ∃ L, o = some L ∧ (f L).all (·.2) = true := by
  cases o with
  | none => exact absurd h (by simp only [optParts, hg]; decide)
  | some L => exact ⟨L, rfl, h⟩

/-- **`LayoutAt.*`**: the layout that the memory holds at `1896(%rsp)` is `L`, and it is there; each key's text is a conjunct of `LayoutAt`. -/
theorem layoutAtKey_of (hp : (layoutKeyParts s).all (·.2) = true) :
    ∃ L, layoutOf s (s.frameAt 1896) = some L ∧ ProverAsm.Contract.Bus.Callees.LayoutAt s.data.dmem (frameAt s.data 1896) L := by
  obtain ⟨L, hL, hp⟩ := match_parts (layoutOf s (s.frameAt 1896)) (layoutKeyFor s) [("no layout at 1896(%rsp)", false)] hp rfl
  simp only [layoutKeyFor, List.all_cons, List.all_nil, Bool.and_true] at hp
  exact ⟨L, hL, layoutAt_of hp⟩

/-- **The premise over all later states** (`forall`): with the runtime's blocks mapped, none of the runtime's, and off what the drop leaves and writes (`Still`), the layout at `1896(%rsp)` is as it was. -/
theorem layoutStill_of (hf : fits s.dataRegions = true) (hp : (layoutStillParts R s).all (·.2) = true) :
    ∃ L, layoutOf s (s.frameAt 1896) = some L ∧ ∀ (σ' : RtState) (m' : MachineData),
      Still oodStack (s.σP R) s.data (traceBlocks s.data.dmem (frameAt s.data 536)) σ' m' →
      (∀ i < 208, m'.dmem.get? (frameAt s.data (1896 + i)) = s.data.dmem.get? (frameAt s.data (1896 + i))) →
      ProverAsm.Contract.Bus.Callees.LayoutAt m'.dmem (frameAt s.data 1896) L := by
  obtain ⟨L, hL, hp⟩ := match_parts (layoutOf s (s.frameAt 1896)) (layoutStillFor R s) [("no layout at 1896(%rsp)", false)] hp rfl
  refine ⟨L, hL, fun σ' m' hS hk ↦ ?_⟩
  · simp only [layoutStillFor, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
    obtain ⟨h1, -, h3, h4, h5, h6⟩ := hp
    refine ProverAsm.Contract.Bus.Callees.layoutAt_move (d := s.data.dmem) (layoutAt_of h1) (fun i hi ↦ ?_) (fun q hq ↦ ?_)
    · have := hk i hi
      rwa [show frameAt s.data (1896 + i) = frameAt s.data 1896 + BitVec.ofNat 64 i by
        unfold frameAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
    · rw [lay_eq hf] at hq
      obtain ⟨b, hb, hqb⟩ := hq
      have hpos : 0 < b.2 := by
        unfold InRange at hqb
        omega
      have hbs : b ∈ (layoutBlocksOf s (s.frameAt 1896) L).filter fun b ↦ decide (0 < b.2) := List.mem_filter.mpr ⟨hb, decide_eq_true hpos⟩
      refine hS.get q ⟨⟨isSome_of_mapped (mappedAt_of (List.all_eq_true.mp h3 b hbs)) hqb, offOwn_of (List.all_eq_true.mp h4 b hbs) hqb⟩, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rw [trace_eq hf] at hx
        exact sepB_of h5 (inRegions_of_mem hbs hqb) hx
      · exact sepB_of h6 (inRegions_of_mem hbs hqb) ⟨stkR s, List.mem_cons_self .., by rwa [scratchRet, Stop.rsp_data] at hx⟩
      · refine sepB_of h6 (inRegions_of_mem hbs hqb) ⟨fragR s, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        unfold Fragment.InFrag Fragment.fragBase at hx
        rwa [Stop.rsp_data] at hx

/-! ## `OodStart.consts`, `OodStart.claim`, `OodStart.errno` -/

/-- **`OodStart.consts`, `OodStart.claim`, `OodStart.errno`**. -/
theorem constsClaim_of (hp : (constsClaimParts R s).all (·.2) = true) :
    (∀ r ∈ ProverAsm.Commit.X64.Ood.Entry.commitConsts, Apart r.1 r.2 (frameAt s.data 8) 2880) ∧
      (∀ q, InRange claimOnceSlot.1 claimOnceSlot.2 q → ¬ (s.σP R).own q ∧ ¬ scratchRet s.data oodStack q ∧ ¬ Fragment.InFrag s.data 2888 q) ∧
      ∀ q, InRange (gotAddr "__errno_location") 8 q → ¬ (s.σP R).own q := by
  simp only [constsClaimParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hp
  simp only [regionsApartB, Bool.and_eq_true, List.all_eq_true] at h1
  refine ⟨fun r hr ↦ apart_of (h1.2 r hr _ (List.mem_singleton_self _)), fun q hq ↦ ⟨offOwn_of h2 hq, fun hx ↦ ?_, fun hx ↦ ?_⟩, fun q hq ↦ offOwn_of h4 hq⟩
  · exact regionsApart_of h3 q ⟨_, List.mem_singleton_self _, hq⟩ ⟨stkR s, List.mem_cons_self .., by rwa [scratchRet, Stop.rsp_data] at hx⟩
  · refine regionsApart_of h3 q ⟨_, List.mem_singleton_self _, hq⟩ ⟨fragR s, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    unfold Fragment.InFrag Fragment.fragBase at hx
    rwa [Stop.rsp_data] at hx

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Start
