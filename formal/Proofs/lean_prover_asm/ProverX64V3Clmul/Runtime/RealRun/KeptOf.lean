module

public import ProverX64V3Clmul.Runtime.RealRun.Kept
public import ProverX64V3Clmul.Runtime.RealRun.CallImageOf
public import ProverX64V3Clmul.Runtime.RealRun.CutStateOf
public import ProverX64V3Clmul.Runtime.RealRun.TopoImage
public import ProverX64V3Clmul.Execute.ExecOnce.KeptLate
public import ProverX64V3Clmul.Execute.ExecOnce.AfterError
public import ProverAsm.Contract.Prove.ReadyShared
import ProverAsm.Heavy

/-!
# The checks at a call's return give `KeptState`, `PoolNames` and `Late`

`Stop.σK rs ob R s`: the runtime's state at the stop, `Stop.σP` with the workers' records `rs`, so that a worker that has not started has its record too, and without the caller's objects `ob`.

- **`keptState_of`**: `keptParts` gives `KeptState`, where `TABLE` is not built;
- **`poolNames_of`**: `namesParts` gives `PoolNames`; `poolReady_of_records`, `poolPlaces_of`: its parts;
- **`late_of`**: `lateParts` gives `Late` from `s` to `s2`, in the memory `midMem`: `s2`'s with the caller's stack as at `s`. The runtime's invariant there is a model choice, a hypothesis;
- **`between_of`**: the workers' step, then the caller's, give `Between`; **`callerInput_of`**: `laterParts` gives `CallerInput` of the second call (`laterCtx`); **`callOff_of`**: its objects are
  off the bytes that the process keeps;
- `liveApart_of`: `rtPreB` gives `LiveApart` and `GotSlots`.

Nothing here says that a stop is one that a run of Prove has: the record says it.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverAsm.Statement.Commit.X64 (InRegions PoolReady)

@[expose] public section

/-- **The runtime's state**, each worker's record by the list `rs`. `ob`: the later call's objects, which are the caller's and not the runtime's. -/
def Stop.σK [Kraken.Labels] (rs : List (BitVec 64)) (ob : List (BitVec 64 × Nat)) (R : Rec) (s : Stop) : RtState := { s.σP R with own := fun p ↦ (s.σP R).own p ∧ ¬ InRegions ob p, thr := fun i ↦ rs.getD i 0 }

/-- **The memory between the two steps**: that of `s2`, with the caller's stack as at `s`. -/
noncomputable def midMem (s s2 : Stop) : DataMem :=
  writeBytes s2.data.dmem (callerRange s).1 (fun i ↦ (s.data.dmem.get? ((callerRange s).1 + BitVec.ofNat 64 i)).getD 0) (callerRange s).2

end

public section

section
variable [Kraken.Labels] {R : Rec} {s s2 : Stop} {rs : List (BitVec 64)} {ob : List (BitVec 64 × Nat)} {q : BitVec 64}

/-! ## The state

`Stop.σK` and `Stop.σP` differ in the records and in the caller's objects. Each fact goes from one to the other by these equations. Without them the kernel compares the two states, and it unfolds the stop's words. -/

theorem ownK_eq : (s.σK rs ob R).own = fun p ↦ (s.σP R).own p ∧ ¬ InRegions ob p := Eq.refl (fun p ↦ (s.σP R).own p ∧ ¬ InRegions ob p)

theorem ownK_iff : (s.σK rs ob R).own q ↔ (s.σP R).own q ∧ ¬ InRegions ob q := by rw [ownK_eq]

theorem ownK_le {p : BitVec 64} (h : (s.σK rs ob R).own p) : (s.σP R).own p := (ownK_iff.mp h).1

theorem liveK_eq : (s.σK rs ob R).live = (s.σP R).live := (Eq.refl (s.liveBV.getD []) : (s.σK rs ob R).live = _).trans (Eq.refl _ : _ = (s.σP R).live)

theorem tlsK_eq : (s.σK rs ob R).tls = (s.σP R).tls := (Eq.refl s.tbs : (s.σK rs ob R).tls = _).trans (Eq.refl _ : _ = (s.σP R).tls)

/-- The records are the list's at both stops. -/
theorem thrK_eq : (s2.σK rs ob R).thr = (s.σK rs ob R).thr := (Eq.refl (fun i ↦ rs.getD i 0) : (s2.σK rs ob R).thr = _).trans (Eq.refl _ : _ = (s.σK rs ob R).thr)

theorem tlsK_same (h : s2.tbs = s.tbs) : (s2.σK rs ob R).tls = (s.σK rs ob R).tls := ((Eq.refl s2.tbs : (s2.σK rs ob R).tls = _).trans h).trans (Eq.refl _ : _ = (s.σK rs ob R).tls)

theorem liveK_same (h : s2.liveBV = s.liveBV) : (s2.σK rs ob R).live = (s.σK rs ob R).live :=
  ((Eq.refl (s2.liveBV.getD []) : (s2.σK rs ob R).live = _).trans (congrArg (·.getD []) h)).trans (Eq.refl _ : _ = (s.σK rs ob R).live)

theorem tlsScratch_congr {σ σ' : RtState} {T off : Nat} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {d : DataMem} (ho : ∀ {p}, σ'.own p → σ.own p) (hl : σ'.live = σ.live) (ht : σ'.tls = σ.tls)
    (h : TlsScratch σ T tbs off lines d) : TlsScratch σ' T tbs off lines d := by
  unfold TlsScratch at h ⊢
  rw [hl, ht]
  exact fun i hi ↦
    have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h i hi
    ⟨h1, h2, h3, fun p hp ↦ ⟨fun hx ↦ (h4 p hp).1 (ho hx), (h4 p hp).2⟩, h5, fun p hp ↦ ⟨(h6 p hp).1, fun hx ↦ (h6 p hp).2.1 (ho hx), (h6 p hp).2.2⟩, h7⟩

theorem gPowTables_congr {σ σ' : RtState} {d : DataMem} (ho : ∀ {p}, σ'.own p → σ.own p) (hl : σ'.live = σ.live) (h : ProverAsm.Statement.Build.X64.GPowTablesAt σ d) :
    ProverAsm.Statement.Build.X64.GPowTablesAt σ' d := by
  unfold ProverAsm.Statement.Build.X64.GPowTablesAt at h ⊢
  rw [hl]
  exact ⟨fun i hi hx ↦ h.1 i hi (ho hx), h.2⟩

theorem notOwnK {p : BitVec 64} (h : ¬ (s.σP R).own p) : ¬ (s.σK rs ob R).own p := fun hx ↦ h (ownK_le hx)

/-! ## The sets are in the regions -/

omit [Kraken.Labels] in
theorem static_in {l : List (Label × Nat)} [Kraken.Labels] {x : Label × Nat} (hx : x ∈ l) (h : InRange (addrOf x.1) x.2 q) : InRegions (staticRanges l) q :=
  ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, h⟩

theorem startOf_in (h : StartMem (s.σK rs ob R) s.threadCount s.tbs q) : InRegions (startOf rs s) q := by
  rw [startOf, inRegions_append]
  rcases h with ⟨i, h0, hi, h | ⟨l, hl, h⟩⟩ | ⟨l, hl, h⟩
  · exact .inl ⟨_, List.mem_flatMap.mpr ⟨i, mem_pos h0 hi, List.mem_cons_self ..⟩, h⟩
  · exact .inl ⟨_, List.mem_flatMap.mpr ⟨i, mem_pos h0 hi, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩, h⟩
  · exact .inr (static_in hl h)

theorem lateOf_in (h : LateMem (s.σK rs ob R) s.threadCount s.tbs q) : InRegions (lateOf rs s) q := by
  rw [lateOf, inRegions_append]
  rcases h with h | ⟨i, h0, hi, h⟩
  · exact .inl (startOf_in h)
  · exact .inr ⟨_, List.mem_map.mpr ⟨i, mem_pos h0 hi, rfl⟩, h⟩

theorem lateOwn_in (h : LateOwn (s.σK rs ob R) s.threadCount s.tbs q) : InRegions (lateOwnRanges rs s) q := by
  rw [lateOwnRanges, inRegions_append]
  rcases h with ⟨i, h0, hi, h | ⟨l, hl, h⟩⟩ | ⟨i, h0, hi, h⟩
  · exact .inl ⟨_, List.mem_flatMap.mpr ⟨i, mem_pos h0 hi, List.mem_cons_self ..⟩, h⟩
  · exact .inl ⟨_, List.mem_flatMap.mpr ⟨i, mem_pos h0 hi, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩, h⟩
  · exact .inr ⟨_, List.mem_map.mpr ⟨i, mem_pos h0 hi, rfl⟩, h⟩

theorem lateMem_of_records (h : InRegions (lateOf rs s) q) : LateMem (s.σK rs ob R) s.threadCount s.tbs q := by
  simp only [lateOf, startOf, inRegions_append] at h
  rcases h with (⟨r, hr, hin⟩ | ⟨r, hr, hin⟩) | ⟨r, hr, hin⟩
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h0, hi⟩ := mem_filter_pos hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl (.inl ⟨i, h0, hi, .inl hin⟩)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact .inl (.inl ⟨i, h0, hi, .inr ⟨l, hl, hin⟩⟩)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact .inl (.inr ⟨l, hl, hin⟩)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h0, hi⟩ := mem_filter_pos hi
    exact .inr ⟨i, h0, hi, hin⟩

theorem poolProg_in (h : PoolProg (s.tbs 0) s.workerIdCell q) : InRegions (poolProgRanges s) q := by
  simp only [poolProgRanges, inRegions_append, inRegions_cons]
  rcases h with h | h | h | h | ⟨l, hl, h⟩
  · exact .inl (.inl (.inl (dispatchStatics_in h)))
  · exact .inl (.inl (.inr (.inl h)))
  · exact .inl (.inl (.inr (.inr (.inl (by rw [h]; simp [InRange])))))
  · exact .inl (.inr (threadRo_inRegions h))
  · exact .inr (static_in hl h)

/-! ## The pool -/

theorem threadOf_rec (hf : fits s.dataRegions = true) {i : Nat} (h : s.threadRec i = rs.getD i 0) : threadOf s.data.dmem s.workers i = (s.σK rs ob R).thr i :=
  (threadOf_eq hf i).trans h

/-- **The checks of `readyParts`**, by name. -/
structure ReadyChecks (rs : List (BitVec 64)) (R : Rec) (s : Stop) : Prop where
  topology : topologyAtB s = true
  two : 2 ≤ s.threadCount
  pre : poolPreB R s = true
  poolLive : (s.pool, poolBytes) ∈ s.liveBV.getD []
  arrayLive : (s.workers, workerBytes * s.threadCount) ∈ s.liveBV.getD []
  records : ∀ i, 0 < i → i < s.threadCount → (rs.getD i 0, threadBytes) ∈ s.liveBV.getD [] ∧ (rs.getD i 0, threadBytes) ≠ (s.workers, workerBytes * s.threadCount) ∧ (rs.getD i 0).toNat % 8 = 0
  handles : ∀ i < s.threadCount, s.started i = true → ((s.threadRec i, threadBytes) ∈ s.liveBV.getD [] ∧ (s.threadRec i, threadBytes) ≠ (s.workers, workerBytes * s.threadCount)) ∧
    (i = 0 ∨ s.threadRec i = rs.getD i 0)
  cell : WordAt s.data.dmem s.workerIdCell 8 0
  cellWrap : NoWrap s.workerIdCell 8
  scratch : tlsScratchB R s = true
  poolStatic : mappedAtB s (addrOf poolLabel) poolStaticBytes = true
  panic : noPanicB s = true
  got : cellsGotB s = true
  off : ∀ q, InRegions (lateOf rs s) q → ¬ InRegions ([(s.pool, poolBytes), (s.workers, workerBytes * s.threadCount)] ++ dispatchRanges s ++ [panicRange]) q
  inTask : ∀ q, InRegions (lateOf rs s) q → ¬ InRegions [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)] q
  threads : ∀ i, 0 < i → i < s.threadCount → s.tbs i ≠ 0
  ro : ∀ q, InRegions threadRoRanges q → ¬ InRegions (poolRanges s ++ lateOf rs s) q
  ids : workerIdsSetB s = true

theorem readyChecks_of (h : (readyParts rs R s).all (·.2 ()) = true) : ReadyChecks rs R s := by
  simp only [readyParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨h1, ⟨hT, h2⟩, ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, ⟨w1, w2⟩, h4, ⟨p1, p2⟩, h8, h9, ⟨⟨a1, a2⟩, a3⟩, h11⟩ := h
  refine ⟨h1, hT, h2, l1, l2, fun i h0 hi ↦ ?_, fun i hi hs ↦ ?_, wordAt_of w1, noWrap_of w2, h4, p1, p2, h8, regionsApart_of h9, regionsApart_of a1, fun i h0 hi ↦ ?_, regionsApart_of a3, h11⟩
  · have := List.all_eq_true.mp l3 i (mem_pos h0 hi)
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · have := List.all_eq_true.mp l4 i (List.mem_range.mpr hi)
    rw [hs, Bool.not_true, Bool.false_or] at this
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at this
    exact this
  · exact of_decide_eq_true (List.all_eq_true.mp a2 i (mem_pos h0 hi))

theorem poolPre_records (h : poolPreB R s = true) : PoolPre s.pool s.workers s.threadCount (s.tbs 0 + addrOf inTaskDtpoffLabel) s.workerIdCell (s.σK rs ob R) s.data.dmem :=
  have P := poolPre_of h
  ⟨P.align, P.closed, P.pool, P.workers, P.statics, P.itApart, P.cellApart, fun q hq ↦ notOwnK (P.own q hq), P.got, P.parker, P.parkAligned⟩

theorem ReadyChecks.live (C : ReadyChecks rs R s) (hf : fits s.dataRegions = true) : PoolLive (s.σK rs ob R) s.pool s.workers s.threadCount s.data.dmem :=
  ⟨C.poolLive, C.arrayLive, fun i hi ho ↦ by rw [threadOf_eq hf]; exact (C.handles i hi (started_of hf ho)).1,
    fun i h0 hi ↦ ⟨(C.records i h0 hi).1, (C.records i h0 hi).2.1,
      fun ho ↦ threadOf_rec (R := R) (ob := ob) hf ((C.handles i hi (started_of hf ho)).2.resolve_left (Nat.ne_of_gt h0)), (C.records i h0 hi).2.2⟩⟩

theorem ReadyChecks.lateOff (C : ReadyChecks rs R s) : LateOff (s.σK rs ob R) s.pool s.workers s.threadCount s.tbs s.workerIdCell := fun _ q hq ↦ by
  have h := C.off q (lateOf_in hq)
  simp only [inRegions_append, inRegions_cons, not_or] at h
  exact ⟨h.1.1.1, h.1.1.2.1, fun hd ↦ h.1.2 (dispatchStatics_in hd), fun hd ↦ h.2.1 hd⟩

theorem ReadyChecks.rest (C : ReadyChecks rs R s) (hf : fits s.dataRegions = true) : ¬ LateMem (s.σK rs ob R) s.threadCount s.tbs (s.tbs 0 + addrOf inTaskDtpoffLabel) ∧
    (∀ i, 0 < i → i < s.threadCount → (s.σK rs ob R).tls i ≠ 0) ∧ ∀ q, ThreadRo q → ¬ PoolMem s.pool s.workers s.threadCount s.data.dmem q ∧ ¬ LateMem (s.σK rs ob R) s.threadCount s.tbs q :=
  ⟨fun hq ↦ C.inTask _ (lateOf_in hq) ⟨_, List.mem_singleton_self _, by simp [InRange]⟩, C.threads,
    fun q hq ↦ ⟨fun hp ↦ C.ro q (threadRo_inRegions hq) (inRegions_append.mpr (.inl (poolMem_in hf hp))), fun hp ↦ C.ro q (threadRo_inRegions hq) (inRegions_append.mpr (.inr (lateOf_in hp)))⟩⟩

/-- **The check of `PoolReady`** with the records `rs`: a worker may not have started. -/
theorem poolReady_of_records (C : ReadyChecks rs R s) : PoolReady (s.σK rs ob R) s.threadCount s.pool s.workers s.workerIdCell s.scratches s.data.dmem :=
  have hf := fits_of_mapped C.poolStatic
  ⟨⟨topologyAt_of C.topology, fun _ ↦ poolPre_records C.pre, C.cell, tlsScratch_congr ownK_le liveK_eq tlsK_eq (tlsScratch_of (R := R) C.scratch), rfl, C.cellWrap, fun _ ↦ C.live hf, mappedAt_of C.poolStatic, wordAt_of C.panic⟩,
    cellsGot_of C.got, C.lateOff, fun _ ↦ C.rest hf, workerIdsSet_of C.ids⟩

/-- **The check of `PoolPlaces`.** -/
theorem poolPlaces_of (hf : fits s.dataRegions = true) (h : (placesParts rs s).all (·.2 ()) = true) :
    PoolPlaces (s.σK rs ob R) s.threadCount s.pool s.workers s.workerIdCell s.scratches s.data.dmem := by
  simp only [placesParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h1'⟩, h2, h3, h4⟩ := h
  have idm {i} (hi : i < s.threadCount) : (s.tbs i + addrOf workerIdDtpoffLabel, 8) ∈ (List.range s.threadCount).map fun i ↦ (s.tbs i + addrOf workerIdDtpoffLabel, 8) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have cellm {i q} (h0 : 0 < i) (hi : i < s.threadCount) (hq : InRange (scratchCell (s.tbs i) scratchOff) scratchCellBytes q) :
      InRegions ((othersOf s).map fun i ↦ (scratchCell (s.tbs i) scratchOff, scratchCellBytes)) q := ⟨_, List.mem_map.mpr ⟨i, mem_pos h0 hi, rfl⟩, hq⟩
  refine ⟨⟨fun q hq w hw h ↦ regionsApart_of h1 q (startOf_in hq) ⟨_, idm hw, h⟩, fun w _ hw ↦ noWrap_of (List.all_eq_true.mp h1' _ (idm hw))⟩, fun i hi q hq ↦ ?_, fun i h0 hi q hq hp ↦ ?_,
    fun i h0 hi q hq hs ↦ ?_⟩
  · have h := regionsApart_of h2 q (line_in hi hq)
    rw [inRegions_append, not_or] at h
    exact ⟨fun hp ↦ h.1 (poolMem_in hf hp), fun j h0 hj hin ↦ h.2 ⟨_, List.mem_map.mpr ⟨j, mem_pos h0 hj, rfl⟩, hin⟩⟩
  · exact regionsApart_of h3 q ⟨_, List.mem_map.mpr ⟨i, mem_pos h0 hi, rfl⟩, hq⟩ (poolProg_in hp)
  · refine regionsApart_of h4 q (inRegions_append.mpr ?_) (inRegions_append.mpr hs)
    rcases hq with hq | hq
    · exact .inl ⟨_, List.mem_map.mpr ⟨i, mem_pos h0 hi, rfl⟩, hq⟩
    · obtain ⟨r, hr, hin⟩ := threadWord_in hq
      exact .inr ⟨r, List.mem_flatMap.mpr ⟨i, mem_pos h0 hi, hr⟩, hin⟩

/-- The bytes that a clause of `PoolNames` speaks of. -/
theorem poolHeld_in (hf : fits s.dataRegions = true) (h : PoolMem s.pool s.workers s.threadCount s.data.dmem q ∨ InRegions (s.scratches.regions s.threadCount) q ∨
    (∃ i < s.threadCount, ThreadWord s.tbs i q) ∨ 2 ≤ s.threadCount ∧ LateOwn (s.σK rs ob R) s.threadCount s.tbs q) : InRegions (poolHeldRanges rs s) q := by
  simp only [poolHeldRanges, inRegions_append]
  rcases h with h | h | ⟨i, hi, h⟩ | ⟨hT, h⟩
  · exact .inl (.inl (.inl (poolMem_in hf h)))
  · exact .inl (.inl (.inr h))
  · obtain ⟨r, hr, hin⟩ := threadWord_in h
    exact .inl (.inr ⟨r, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hr⟩, hin⟩)
  · rw [ite_eq_left hT]
    exact .inr (lateOwn_in h)

theorem still_in (hf : fits s.dataRegions = true) (h : Still (s.tbs 0) s.data.dmem q) : InRegions (stillRanges s) q := by
  simp only [stillRanges, inRegions_append, inRegions_cons]
  rcases h with h | ⟨l, hl, h⟩ | h
  · exact .inl (.inl (by rwa [powers_eq hf] at h))
  · exact .inl (.inr (static_in hl h))
  · exact .inr (.inl h)

/-- **The check of `PoolNames`**, the memory `M` that of `heldRanges`. -/
theorem poolNames_of (h : (namesParts rs R s).all (·.2 ()) = true) :
    2 ≤ s.threadCount ∧ fits s.dataRegions = true ∧
      PoolNames (s.σK rs ob R) (s.tbs 0) (s.tbs 0 + addrOf workerIdDtpoffLabel) scratchOff (InRegions (heldRanges rs s)) s.data.dmem s.threadCount s.pool s.workers s.scratches := by
  simp only [namesParts, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have C := readyChecks_of (R := R) h1
  have hT := C.two
  have hf := fits_of_mapped C.poolStatic
  have hr := poolReady_of_records (ob := ob) C
  refine ⟨hT, hf, rfl, rfl, hr, fun _ ↦ poolPlaces_of hf h2, fun p hp ↦ ?_⟩
  have hin := poolHeld_in hf hp
  exact ⟨by simp only [heldRanges, inRegions_append]; exact .inl (.inl hin), fun hs ↦ regionsApart_of h3 p hin (still_in hf hs)⟩

/-! ## The runtime -/

/-- `rtPreB` gives the runtime's live blocks and its GOT slots: no invariant is needed for them. -/
theorem liveApart_of {S : Nat} (h : rtPreB R s S = true) : LiveApart (s.σK rs ob R) s.data.dmem ∧ GotSlots (s.σK rs ob R) s.data.dmem := by
  simp only [rtPreB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, -⟩, hdis⟩, hmap⟩, -⟩, hslot⟩, hgo⟩, hlg⟩, hpw⟩, -⟩ := h
  have hmap' := liveMapped_of (σ := s.σK rs ob R) hmap
  refine ⟨⟨fun b hb i hi ho ↦ ?_, liveDisjoint_of (σ := s.σK rs ob R) hdis, hmap'⟩, fun l hl ↦ ?_, fun b hb l hl i hi hin ↦ ?_, hpw.imp fun h ↦ apart_of h⟩
  · exact (ownK_le ho).1.2 ⟨b, hb, inRange_add (by have := (hmap' b hb).2.2.2.1; omega) hi⟩
  · have := hslot l hl
    exact ⟨wordAt_of this.1, noWrap_of this.2, fun i hi ho ↦
      regionsApart_of hgo _ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩ (ownK_le ho).1.1⟩
  · exact regionsApart_of hlg _ ⟨b, hb, hin⟩ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩

/-! ## The late step -/

omit [Kraken.Labels] in
/-- The memory between the two steps, by address. -/
theorem midMem_get (hn : (callerRange s).2 ≤ 2 ^ 64) (hm : Mapped s.data.dmem (callerRange s).1 (callerRange s).2) :
    (InRange (callerRange s).1 (callerRange s).2 q → (midMem s s2).get? q = s.data.dmem.get? q) ∧
      (¬ InRange (callerRange s).1 (callerRange s).2 q → (midMem s s2).get? q = s2.data.dmem.get? q) := by
  unfold midMem
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : (q - (callerRange s).1).toNat < (callerRange s).2 := h
    rw [get?_writeBytes _ _ _ _ _ hn, ite_eq_left h', add_ofNat_sub]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (isSome_of_mapped hm h)
    rw [hx]
    rfl
  · have h' : ¬ (q - (callerRange s).1).toNat < (callerRange s).2 := h
    rw [get?_writeBytes _ _ _ _ _ hn, ite_eq_right h']

omit [Kraken.Labels] in
/-- The array's entries but the dispatcher's. -/
theorem entries_of {wp : BitVec 64} {T : Nat} (h : InRange (wp + BitVec.ofNat 64 workerBytes) (workerBytes * (T - 1)) q) :
    ∃ i, 0 < i ∧ i < T ∧ InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q := by
  have h24 : workerBytes = 24 := rfl
  rw [h24] at h ⊢
  have h : (q - (wp + BitVec.ofNat 64 24)).toNat < 24 * (T - 1) := h
  obtain ⟨k, hk⟩ : ∃ k, k = (q - (wp + BitVec.ofNat 64 24)).toNat := ⟨_, rfl⟩
  rw [← hk] at h
  refine ⟨k / 24 + 1, by omega, by omega, ?_⟩
  have e : q - (wp + BitVec.ofNat 64 (24 * (k / 24 + 1))) = BitVec.ofNat 64 (k % 24) := by
    have e1 : q = wp + BitVec.ofNat 64 24 + BitVec.ofNat 64 k := by rw [hk, add_ofNat_sub]
    have e2 : BitVec.ofNat 64 24 + BitVec.ofNat 64 k = BitVec.ofNat 64 (24 * (k / 24 + 1)) + BitVec.ofNat 64 (k % 24) := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1
      omega
    rw [e1, BitVec.add_assoc, e2, ← BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 64 (k % 24)), BitVec.add_sub_cancel]
  show (q - _).toNat < 24
  rw [e, BitVec.toNat_ofNat]
  omega

theorem lateFree_of (h : InRegions (lateFreeRanges rs s) q) : LateFree (s.σK rs ob R) s.workers s.threadCount s.tbs q := by
  rw [lateFreeRanges, inRegions_append] at h
  rcases h with h | ⟨r, hr, h⟩
  · exact .inl (lateMem_of_records h)
  · obtain rfl := List.mem_singleton.1 hr
    exact .inr (entries_of h)

/-- **The facts of `lateParts`**, with the memory between the two steps. -/
structure LateChecks (rs : List (BitVec 64)) (ob : List (BitVec 64 × Nat)) (R : Rec) (s s2 : Stop) : Prop where
  fits0 : fits s.dataRegions = true
  fits2 : fits s2.dataRegions = true
  live : s2.liveBV = s.liveBV
  tbs : s2.tbs = s.tbs
  own : ∀ r ∈ s2.ownRanges R, runtimeOrFreshB R s r = true
  tls : ∀ {q}, InRegions s.tlsRanges q → InRegions s2.tlsRanges q
  regions : ∀ g ∈ s.dataRegions, (BitVec.ofNat 64 g.base, g.size) ∈ s.ownRanges R ∨ mappedAtB s2 (BitVec.ofNat 64 g.base) g.size = true
  tlsMapped : ∀ r ∈ s2.tlsRanges, mappedAtB s2 r.1 r.2 = true
  caller : Mapped s.data.dmem (callerRange s).1 (callerRange s).2
  callerN : (callerRange s).2 ≤ 2 ^ 64
  same1 : ∀ g ∈ s.dataRegions, (BitVec.ofNat 64 g.base, g.size) ∈ s.ownRanges R ∨ sameOffB s s2 (callerRange s :: lateFreeRanges rs s) (BitVec.ofNat 64 g.base) g.size = true
  same2 : ∀ b ∈ s.liveBV.getD [], sameOffB s s2 (callerRange s :: lateFreeRanges rs s) b.1 b.2 = true
  same3 : ∀ r ∈ s.tlsRanges, sameOffB s s2 (callerRange s :: lateFreeRanges rs s) r.1 r.2 = true
  objsMapped : ∀ r ∈ ob, mappedAtB s2 r.1 r.2 = true
  objsSame : ∀ r ∈ ob, sameOffB s s2 (callerRange s :: lateFreeRanges rs s) r.1 r.2 = true
  hole : HoleUnmapped s2.data.dmem
  count : s2.threadCount = s.threadCount
  array : s2.workers = s.workers
  arrayMapped : Mapped s2.data.dmem s.workers (workerBytes * s.threadCount)
  arrayN : workerBytes * s.threadCount < 2 ^ 64
  away : ∀ q, InRange (callerRange s).1 (callerRange s).2 q → ¬ InRegions ((s.workers, workerBytes * s.threadCount) :: idRangesOf s ++ runtimeGotRanges) q
  handles : ∀ i, 0 < i → i < s.threadCount → (s.started i = true → s2.started i = true ∧ s.threadRec i = rs.getD i 0) ∧ (s2.started i = true → s2.threadRec i = rs.getD i 0)
  ids : WorkerIdsSet s2.threadCount s2.workers s2.tbs s2.data.dmem

omit [Kraken.Labels] in
/-- For variables: with the stop's words in the place of `a` and `b`, the kernel evaluates them. -/
private theorem lt_of_start {a : BitVec 64} {b : Nat} (h0 : 0 < a.toNat) (h : NoWrap a b) : b < 2 ^ 64 := by
  unfold NoWrap at h
  omega

theorem lateChecks_of (h : ((lateParts rs ob R s s2).all fun f ↦ f.2.all (·.2 ())) = true) : rtPreB R s2 8 = true ∧ LateChecks rs ob R s s2 := by
  simp only [lateParts, sameButB, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨r1, hlive, ⟨r5, -⟩, ⟨o1, o2⟩, ⟨k1, k2, k3, ⟨c0, c1⟩, c2, k4⟩, ⟨⟨m1, m2, m3⟩, m4⟩, ⟨h12, h12'⟩, ⟨⟨hT, hW⟩, ⟨a1, a2⟩, hh⟩, hid⟩ := h
  have cw := noWrap_of c0
  refine ⟨r1, fits_of_mapped k3, h12, hlive, tbs_eq (eq_of_beq r5), List.all_eq_true.mp o1, fun ⟨b, hb, hin⟩ ↦ ⟨b, List.contains_iff_mem.mp (List.all_eq_true.mp o2 b hb), hin⟩, fun g hg ↦ ?_,
    List.all_eq_true.mp k2, mappedAt_of c1, by unfold NoWrap at cw; omega, fun g hg ↦ ?_, List.all_eq_true.mp m2, List.all_eq_true.mp m3, List.all_eq_true.mp k4, List.all_eq_true.mp m4, hole_of h12 h12', hT, hW, mappedAt_of a1, ?_,
    fun q hq ↦ regionsApart_of a2 q ⟨_, List.mem_singleton_self _, hq⟩, fun i h0 hi ↦ ?_, workerIdsSet_of hid⟩
  · have h := List.all_eq_true.mp k1 g hg
    rwa [Bool.or_eq_true, List.contains_iff_mem] at h
  · have h := List.all_eq_true.mp m1 g hg
    rwa [Bool.or_eq_true, List.contains_iff_mem] at h
  · rw [regionsApartB, Bool.and_eq_true, List.all_eq_true] at a2
    have h0 := noWrap_of (a2.1 (s.workers, workerBytes * s.threadCount) (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)))
    dsimp only at h0
    exact lt_of_start hh.1 h0
  · have := List.all_eq_true.mp hh.2 i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this.resolve_left (by omega)
    exact ⟨fun h ↦ ⟨h1.resolve_left (by rw [h]; decide), h3.resolve_left (by rw [h]; decide)⟩, fun h ↦ h2.resolve_left (by rw [h]; decide)⟩

section
variable (C : LateChecks rs ob R s s2)
include C

theorem LateChecks.inC (h : InRange (callerRange s).1 (callerRange s).2 q) : (midMem s s2).get? q = s.data.dmem.get? q := (midMem_get C.callerN C.caller).1 h

theorem LateChecks.offC (h : ¬ InRange (callerRange s).1 (callerRange s).2 q) : (midMem s s2).get? q = s2.data.dmem.get? q := (midMem_get C.callerN C.caller).2 h

theorem LateChecks.mid_kept : Kept s2.data.dmem (midMem s s2) := fun q h ↦ by
  by_cases hc : InRange (callerRange s).1 (callerRange s).2 q
  · rw [C.inC hc]
    exact isSome_of_mapped C.caller hc
  · rwa [C.offC hc]

theorem LateChecks.off (hq : InRegions ((s.workers, workerBytes * s.threadCount) :: idRangesOf s ++ runtimeGotRanges) q) : (midMem s s2).get? q = s2.data.dmem.get? q :=
  C.offC fun hc ↦ C.away q hc hq

theorem LateChecks.entry {i o n j : Nat} (hi : i < s.threadCount) (ho : o + n ≤ workerBytes) (hj : j < n) :
    InRange s.workers (workerBytes * s.threadCount) (s.workers + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) := by
  have hN := C.arrayN
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine inRange_add hN ?_
  have h1 : workerBytes * (i + 1) ≤ workerBytes * s.threadCount := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

/-- The array is as at the second stop. -/
theorem LateChecks.entry_eq {i o n j : Nat} (hi : i < s.threadCount) (ho : o + n ≤ workerBytes) (hj : j < n) :
    (midMem s s2).get? (s.workers + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) = s2.data.dmem.get? (s.workers + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) :=
  C.off (inRegions_append.mpr (.inl (inRegions_cons.mpr (.inl (C.entry hi ho hj)))))

theorem LateChecks.once_iff {i : Nat} (hi : i < s.threadCount) : WordAt (midMem s s2) (onceAddr s.workers i) 4 0 ↔ s2.started i = true := by
  have e : ∀ j < 4, (midMem s s2).get? (onceAddr s.workers i + BitVec.ofNat 64 j) = s2.data.dmem.get? (onceAddr s.workers i + BitVec.ofNat 64 j) := fun j hj ↦ C.entry_eq hi (by decide) hj
  refine ⟨fun h ↦ started_of C.fits2 (by rw [C.array]; exact h.of_agree fun j hj ↦ (e j hj).symm), fun h ↦ ?_⟩
  have hw : WordAt s2.data.dmem (onceAddr s.workers i) 4 0 := ⟨fun j hj ↦ isSome_of_mapped C.arrayMapped (C.entry hi (by decide) hj), by
    rw [wordOf_data C.fits2, ← C.array]
    exact eq_of_beq h⟩
  exact hw.of_agree e

theorem LateChecks.handle_eq {i : Nat} (hi : i < s.threadCount) : threadOf (midMem s s2) s.workers i = s2.threadRec i := by
  have hw : WordAt s2.data.dmem (s.workers + BitVec.ofNat 64 (workerBytes * i + 0)) 8 (ProverAsm.Runtime.wordOf s2.data.dmem (s.workers + BitVec.ofNat 64 (workerBytes * i + 0)) 8) :=
    ⟨fun j hj ↦ isSome_of_mapped C.arrayMapped (C.entry hi (by decide) hj), rfl⟩
  have := (hw.of_agree (d' := midMem s s2) fun j hj ↦ C.entry_eq hi (by decide) hj).2
  rw [Nat.add_zero] at this
  rw [← threadOf_eq C.fits2, C.array]
  unfold threadOf
  rw [this]

theorem LateChecks.woken : ProverAsm.Runtime.Woken s.threadCount s.workers (s.σK rs ob R).thr s.data.dmem (midMem s s2) := fun i h0 hi ↦ by
  refine ⟨fun hw ↦ ?_, fun _ hw ↦ ?_⟩
  · obtain ⟨h2, h3⟩ := (C.handles i h0 hi).1 (started_of C.fits0 hw)
    refine ⟨(C.once_iff hi).2 h2, ?_⟩
    rw [C.handle_eq hi, threadOf_eq C.fits0, h3]
    exact (C.handles i h0 hi).2 h2
  · rw [C.handle_eq hi]
    exact (C.handles i h0 hi).2 ((C.once_iff hi).1 hw)

theorem LateChecks.numbers : WorkerIdsSet s.threadCount s.workers s.tbs (midMem s s2) := fun i h0 hi hw ↦ by
  have W := C.ids
  rw [C.count, C.array, C.tbs] at W
  have h := started_of C.fits2 (i := i) (by
    rw [C.array]
    exact hw.of_agree fun j hj ↦ (C.entry_eq (o := workerOnce) hi (by decide) hj).symm)
  have hw2 : WordAt s2.data.dmem (onceAddr s.workers i) 4 0 := hw.of_agree fun j hj ↦ (C.entry_eq (o := workerOnce) hi (by decide) hj).symm
  refine (W i h0 hi hw2).of_agree fun j hj ↦ C.off (inRegions_append.mpr (.inl (inRegions_cons.mpr (.inr ⟨_, List.mem_map.mpr ⟨i, mem_pos h0 hi, rfl⟩, ?_⟩))))
  exact inRange_add (show 8 < 2 ^ 64 by decide) hj

theorem LateChecks.keptOff (L : ∀ b ∈ s2.liveBV.getD [], Mapped s2.data.dmem b.1 b.2) : KeptOff (s.σK rs ob R).own s.data.dmem (midMem s s2) := fun q ho hm ↦ by
  by_cases hc : InRange (callerRange s).1 (callerRange s).2 q
  · rwa [C.inC hc]
  refine C.mid_kept q ?_
  rw [ownK_iff, not_and_or, not_not] at ho
  rcases ho with ho | ⟨r, hr, hin⟩
  swap
  · exact isSome_of_mapped (mappedAt_of (C.objsMapped r hr)) hin
  rcases notOwn_cases ho with hc | ⟨b, hb, hin⟩ | hc
  · obtain ⟨g, hg, hin, -⟩ := region_of C.fits0 hm
    exact (C.regions g hg).elim (fun h ↦ absurd ⟨_, h, hin⟩ hc) fun h ↦ isSome_of_mapped (mappedAt_of h) hin
  · rw [← C.live] at hb
    exact isSome_of_mapped (L b hb) hin
  · obtain ⟨r, hr, hin⟩ := C.tls hc
    exact isSome_of_mapped (mappedAt_of (C.tlsMapped r hr)) hin

theorem LateChecks.same (hP : ¬ (LateFree (s.σK rs ob R) s.workers s.threadCount s.tbs q ∨ (s.σK rs ob R).own q ∨ (s.data.dmem.get? q).isNone)) : (midMem s s2).get? q = s.data.dmem.get? q := by
  have ho : ¬ (s.σK rs ob R).own q := fun h ↦ hP (.inr (.inl h))
  have hm : (s.data.dmem.get? q).isSome := by
    by_contra hm
    exact hP (.inr (.inr (by rw [← Option.not_isSome, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hm)))
  by_cases hc : InRange (callerRange s).1 (callerRange s).2 q
  · exact C.inC hc
  rw [C.offC hc]
  have free : ¬ InRegions (callerRange s :: lateFreeRanges rs s) q := fun h ↦ (inRegions_cons.mp h).elim hc fun h ↦ hP (.inl (lateFree_of h))
  rw [ownK_iff, not_and_or, not_not] at ho
  rcases ho with ho | ⟨r, hr, hin⟩
  swap
  · exact (sameOff_of (C.objsSame r hr) hin).resolve_right free
  rcases notOwn_cases ho with hc | ⟨b, hb, hin⟩ | ⟨r, hr, hin⟩
  · obtain ⟨g, hg, hin, -⟩ := region_of C.fits0 hm
    exact (C.same1 g hg).elim (fun h ↦ absurd ⟨_, h, hin⟩ hc) fun h ↦ (sameOff_of (r := (BitVec.ofNat 64 g.base, g.size)) h hin).resolve_right free
  · exact (sameOff_of (C.same2 b hb) hin).resolve_right free
  · exact (sameOff_of (C.same3 r hr) hin).resolve_right free

theorem LateChecks.owns (ho : (s2.σK rs ob R).own q) : (s.σK rs ob R).own q ∨ (s.data.dmem.get? q).isNone := by
  by_cases hm : (s.data.dmem.get? q).isSome
  · obtain ⟨⟨⟨⟨r, hr, hin⟩, h2⟩, h3⟩, h4⟩ := ownK_iff.mp ho
    rw [C.live] at h2
    exact .inl (ownK_iff.mpr ⟨⟨⟨runtime_of C.fits0 (C.own r hr) hin hm, h2⟩, fun h ↦ h3 (C.tls h)⟩, h4⟩)
  · exact .inr (by rw [← Option.not_isSome, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hm)

theorem LateChecks.hole_mid (hq : InHole q) (hu : (s.data.dmem.get? q).isNone) : ((midMem s s2).get? q).isNone := by
  rw [C.offC fun hc ↦ by
    have := isSome_of_mapped C.caller hc
    rw [Option.isNone_iff_eq_none.1 hu] at this
    cases this]
  exact C.hole q hq

theorem LateChecks.runtime {rt : Runtime} {σ : RtState} (L : LiveApart σ s2.data.dmem) (G : GotSlots σ s2.data.dmem) (hinv : rt.Inv σ (midMem s s2)) : RtAt rt σ (midMem s s2) :=
  ⟨hinv, ⟨L.1, L.2.1, fun b hb ↦ ⟨fun i hi ↦ C.mid_kept _ ((L.2.2 b hb).1 i hi), (L.2.2 b hb).2⟩⟩,
    fun l hl ↦ ⟨(G.1 l hl).1.of_agree fun _ hi ↦ C.off (inRegions_append.mpr (.inr ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (show 8 < 2 ^ 64 by decide) hi⟩)), (G.1 l hl).2⟩, G.2⟩

end

/-- **The check of `Late`**, from `s` to the memory between the two steps. `hinv`: the runtime's invariant there, a model choice. -/
theorem late_of {rt : Runtime} (h : ((lateParts rs ob R s s2).all fun f ↦ f.2.all (·.2 ())) = true) (hinv : rt.Inv (s2.σK rs ob R) (midMem s s2)) :
    Late rt s.threadCount s.workers s.scratches.tbs (s.σK rs ob R) s.data.dmem (s2.σK rs ob R) (midMem s s2) := by
  obtain ⟨r1, C⟩ := lateChecks_of h
  obtain ⟨L, G⟩ := liveApart_of (rs := rs) (ob := ob) r1
  exact {
    rt := C.runtime L G hinv
    live := liveK_same C.live
    threads := ⟨tlsK_same C.tbs, thrK_eq⟩
    own := fun _ ho ↦ C.owns ho
    kept := C.keptOff fun b hb ↦ (L.2.2 b hb).1
    same := fun _ hP ↦ C.same hP
    hole := fun _ hq hu ↦ C.hole_mid hq hu
    woken := C.woken
    ids := fun _ ↦ C.numbers }

/-! ## The image -/

theorem fileAt_of {I : ObjImage} (h : ((fileParts s I).take 4).all (·.2 ()) = true) : FileAt I s.data.dmem := by
  simp only [fileParts, List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3 h4
  refine ⟨fun t ht ↦ ⟨bytes_of (h1 t ht).1, (h1 t ht).2⟩, fun p hp ↦ bytes_of (h2 p hp), fun w hw ↦ wordAt_of (h3 w hw), fun j hj i hi ↦ ?_⟩
  have h := h4 j hj (j.2[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
  simp only [relWordB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, wordAt_of h.1, h.2⟩

end

section
variable [Host] {R : Rec} {s : Stop} {rs : List (BitVec 64)} {ob : List (BitVec 64 × Nat)}

/-- **The check of `KeptState`**, the memory `M` that of `heldRanges`. `hc`: `TABLE` is not built. -/
theorem keptState_of (h : ((keptParts rs R s).all fun f ↦ f.2.all (·.2 ())) = true) (hc : tableColdB s = true) :
    KeptState (s.σK rs ob R) (s.tbs 0) scratchOff (InRegions (heldRanges rs s)) none s.data := by
  simp only [keptParts, List.all_cons, List.all_nil, List.all_append, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨t1, t2⟩, hn⟩, ⟨s1, s2⟩, g, p1, p2, p3, p4⟩, ⟨f1, f2, f3⟩, hm, ⟨i1, i2, i3⟩, ⟨hf, hh⟩, file, loader, efile, ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, ta, hk, x1, x2, x3, x4⟩ := h
  obtain ⟨hT, -, N⟩ := poolNames_of (R := R) (ob := ob) hn
  have ownK : ∀ {r : BitVec 64 × Nat} {p}, offOwnB R s r = true → InRange r.1 r.2 p → ¬ (s.σK rs ob R).own p := fun h hp ↦ notOwnK (offOwn_of h hp)
  have statics : ∀ l ∈ startStatics, (addrOf l.1, l.2) ∈ staticRanges startStatics := fun l hl ↦ List.mem_map.mpr ⟨l, hl, rfl⟩
  have st : ∀ l ∈ startStatics, (mappedAtB s (addrOf l.1) l.2 = true ∧ noWrapB (addrOf l.1) l.2 = true) ∧ offOwnB R s (addrOf l.1, l.2) = true := fun l hl ↦ by
    have := List.all_eq_true.mp s1 _ (statics l hl)
    simpa only [Bool.and_eq_true] using this
  have table : ∀ {p}, ProverX64V3Clmul.Hints.TableMem none p → InRegions (tableRange :: tableBlocks s) p := fun hp ↦
    inRegions_cons.mpr (.inl (hp.elim id fun ⟨_, h, _⟩ ↦ nomatch h))
  have fl : (fileParts s proveImageAll).all (·.2 ()) = true := by
    rw [← List.take_append_drop 4 (fileParts s proveImageAll), List.all_append, file, loader]
    rfl
  exact {
    ready := {
      topology := .inr ⟨_, t2, topologyAt_of t1⟩
      pool := .inr ⟨_, _, _, _, N⟩
      starts := ⟨fun l hl ↦ mappedAt_of (st l hl).1.1, fun l hl ↦ noWrap_of (st l hl).1.2, fun p ⟨l, hl, hp⟩ ↦
        ⟨ownK (st l hl).2 hp, fun b hb hx ↦ regionsApart_of s2 p (static_in hl hp) ⟨b, hb, hx⟩⟩⟩
      tables := gPowTables_congr ownK_le liveK_eq (gPowTables_of g).1
      tablesMem := fun p hp ↦ by
        rw [powers_eq hf] at hp
        simp only [heldRanges, inRegions_append]
        exact .inr hp
      panic := wordAt_of p1
      env := wordAt_of p2
      random := randomStatics_of p3
      inTask := wordAt_of p4
      thread := fun p hp ↦ by
        simp only [heldRanges, ownThreadRanges, inRegions_append, inRegions_cons]
        rcases hp with hp | hp | hp | hp
        · exact .inl (.inr (.inl hp))
        · exact .inl (.inr (.inr (.inl hp)))
        · exact .inl (.inr (.inr (.inr (.inl hp))))
        · exact .inl (.inr (.inr (.inr (.inr (.inl hp))))) }
    safe := fun p hp ↦ ⟨notOwnK (offOwn_all f1 hp), gotApart_byte (regionsApart_of f2) hp, regionsApart_of f3 p hp⟩
    map := fun p hp ↦ isSome_of_all hm hp
    image := fun r hr ↦ ⟨mappedAt_of (List.all_eq_true.mp i1 r hr), fun q hq ↦ ⟨ownK (List.all_eq_true.mp i2 r hr) hq, fun b hb hx ↦ regionsApart_of i3 q ⟨r, hr, hq⟩ ⟨b, hb, hx⟩⟩⟩
    hole := hole_of hf hh
    file := (fileLoader_of fl).1
    loader := (fileLoader_of fl).2
    execFile := execObjs_eq ▸ fileAt_of efile
    table := ⟨mappedAt_of b1, noWrap_of b2, fun p ⟨r, hr, hq⟩ ↦ by
      obtain rfl := List.mem_singleton.1 hr
      exact ownK b3 hq, gotApart_of b4, wordAt_of hc⟩
    tableApart := fun p hp hx ↦ regionsApart_of ta p hp (table hx)
    keys := fun p hp hx ↦ regionsApart_of hk p hp ⟨_, List.mem_singleton_self _, hx⟩
    objects := by
      rw [← execObjs_eq]
      refine ⟨fun q hq hx ↦ regionsApart_of x1 q hq hx, fun q hq hx ↦ ?_⟩
      rcases hq with hq | hq | ⟨b, hb, hq⟩
      · exact notOwnK (offOwn_all x3 hx) hq
      · have := isSome_of_all x2 hx
        rw [Option.isNone_iff_eq_none.1 hq] at this
        cases this
      · exact regionsApart_of x4 q hx ⟨b, hb, hq⟩ }

/-! ## The caller's step and the second call -/

variable {s2 : Stop} {D : InputDec} {rt : Runtime} {k : Nat} {q : BitVec 64}

/-- Where `TABLE`'s `Once` word is `3`, no table is built. -/
theorem table_none {σ : RtState} {d : DataMem} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (h : ProverX64V3Clmul.Hints.DlogTableAt σ d t)
    (hc : WordAt d (addrOf dlogTableLabel + BitVec.ofNat 64 ProverX64V3Clmul.Hints.onceOff) 4 3) : t = none := by
  cases t with
  | none => rfl
  | some _ => exact absurd (h.2.2.2.2.1.2.symm.trans hc.2) (by decide)

/-- **The bytes that the process keeps** are in `keptByteRanges`, for a state with the live blocks of `s`. -/
theorem keptByte_in {σ : RtState} (hl : σ.live = s.liveBV.getD []) (h : KeptByte σ (s.tbs 0) (InRegions (heldRanges rs s)) none q) : InRegions (keptByteRanges rs s) q := by
  have inK : ∀ {p}, InRegions (heldRanges rs s) p ∨ ProverX64V3Clmul.Hints.TableMem none p → InRegions (heldRanges rs s ++ tableRange :: tableBlocks s) p := fun hp ↦ by
    rw [inRegions_append, inRegions_cons]
    exact hp.imp id fun h ↦ .inl (h.elim id fun ⟨_, h, _⟩ ↦ nomatch h)
  simp only [keptByteRanges, inRegions_append]
  rcases h with (h | ⟨b, hb, ⟨p, hp, hin⟩, hq⟩) | h
  · exact .inl (.inl (inRegions_append.mp (inK h)))
  · refine .inl (.inr ⟨b, List.mem_filter.mpr ⟨hl ▸ hb, ?_⟩, hq⟩)
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun ha ↦ regionsApart_of ha p ⟨b, List.mem_singleton_self _, hin⟩ (inK hp)
  · exact .inr h

/-- **The checks of the workers' step and of the caller's give `Between`**, from `s` to `s2`. `h1`, `h2`: the runtime's invariant after each step, a model choice. `hc`: `TABLE` is not
built at `s2`. -/
theorem between_of (hn : (namesParts rs R s).all (·.2 ()) = true) (hl : ((lateParts rs ob R s s2).all fun f ↦ f.2.all (·.2 ())) = true) (ho : (callerParts rs s).all (·.2 ()) = true)
    (hc : tableColdB s2 = true) (h1 : rt.Inv (s2.σK rs ob R) (midMem s s2)) (h2 : rt.Inv (s2.σK rs ob R) s2.data.dmem) :
    Between rt (s.tbs 0) scratchOff (InRegions (heldRanges rs s)) (s.σK rs ob R) s.data (s2.σK rs ob R) s2.data := by
  obtain ⟨hT, -, N⟩ := poolNames_of (R := R) (ob := ob) hn
  have step : LateStep rt (s.tbs 0) scratchOff (InRegions (heldRanges rs s)) (s.σK rs ob R) s.data.dmem (s2.σK rs ob R) ({ s2.data with dmem := midMem s s2 } : MachineData).dmem :=
    ⟨_, _, _, _, hT, N, late_of hl h1⟩
  refine .caller (.late .refl step) fun t K ↦ ?_
  obtain ⟨r1, C⟩ := lateChecks_of hl
  obtain ⟨L, G⟩ := liveApart_of (rs := rs) (ob := ob) r1
  have off : ∀ {p}, InRegions (keptByteRanges rs s ++ execObjs.readOnly) p → (midMem s s2).get? p = s2.data.dmem.get? p := fun hp ↦ by
    simp only [callerParts, List.all_cons, List.all_nil, Bool.and_true] at ho
    exact C.offC fun hx ↦ regionsApart_of ho _ ⟨_, List.mem_singleton_self _, hx⟩ hp
  have tab : ∀ {p}, InRange tableRange.1 tableRange.2 p → (midMem s s2).get? p = s2.data.dmem.get? p := fun hp ↦ off (by
    simp only [keptByteRanges, inRegions_append, inRegions_cons]
    exact .inl (.inl (.inl (.inr (.inl hp)))))
  obtain rfl : t = none := table_none K.table ((wordAt_of hc).of_agree fun i hi ↦ tab (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add (show ProverX64V3Clmul.Hints.tableBytes < 2 ^ 64 by decide) (show ProverX64V3Clmul.Hints.onceOff + i < ProverX64V3Clmul.Hints.tableBytes by
      have h : ProverX64V3Clmul.Hints.onceOff + 4 ≤ ProverX64V3Clmul.Hints.tableBytes := by decide
      omega)))
  have live : (s2.σK rs ob R).live = s.liveBV.getD [] := (Eq.refl (s2.liveBV.getD []) : (s2.σK rs ob R).live = _).trans (congrArg (·.getD []) C.live)
  refine ⟨⟨⟨rfl, rfl⟩, L, fun p hp ↦ (off ?_).symm, fun p hp ho ↦ ?_, fun _ hb _ ↦ hb, fun _ hb ↦ .inl hb⟩, C.hole, h2, L, G⟩
  · rw [inRegions_append]
    exact hp.imp (keptByte_in live) fun h ↦ execObjs_eq ▸ h
  · rcases hp with (((hp | hp) | ⟨b, hb, -, hin⟩) | ⟨r, hr, hp⟩) | hp
    · exact (K.safe p hp).1 ho
    · exact hp.elim (fun hp ↦ K.table.2.2.1 p ⟨_, List.mem_singleton_self _, hp⟩ ho) fun ⟨_, h, _⟩ ↦ nomatch h
    · obtain ⟨i, hi, rfl⟩ : ∃ i < b.2, p = b.1 + BitVec.ofNat 64 i := ⟨(p - b.1).toNat, hin, (add_ofNat_sub _ _).symm⟩
      exact L.1 b hb i hi ho
    · exact ((K.image r hr).2 p hp).1 ho
    · exact K.objects.2 p (.inl ho) hp

/-- **The context of the second call**, with the state that the first one left. -/
noncomputable def laterCtx (rs : List (BitVec 64)) (ob : List (BitVec 64 × Nat)) (R : Rec) (s : Stop) (rt : Runtime) (k : Nat) : ProverX64V3Clmul.Shim.Ctx where
  k := k
  m0 := s.data
  rt := rt
  S := callStack s
  σ₀ := s.σK rs ob R
  buf := (outBuf s).1
  cap := (outBuf s).2

/-- **The check of `CallerInput`**. -/
theorem callerInput_of (h : (laterParts R s D).all (·.2 ()) = true) : CallerInput (laterCtx rs (laterOwn s D) R s rt k) D.x (InRegions D.regs) := by
  simp only [laterParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, ⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, h3, h4, h5, h6, h8, h10, h12, h14, h15, h16⟩ := h
  have hsi : reg s.data .rsi = s.reg .rsi := Stop.reg_data s .rsi
  have hstk : ∀ {p : BitVec 64}, scratchRet s.data (ProverX64V3Clmul.Shim.frameSize + callStack s) p → InRegions [callStackRange s] p := fun h ↦
    ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at h⟩
  have hgot := fun p hp ↦ gotApart_byte (regionsApart_of h15) (p := p) hp
  have hcap : (outBuf s).2 ≠ 0 := h14
  have hobj : ∀ {p : BitVec 64}, InRegions (laterOwn s D) p → ¬ (s.σK rs (laterOwn s D) R).own p := fun h hx ↦ (ownK_iff.mp hx).2 h
  have hb := o7.resolve_left hcap
  simp only [rtPreB, Bool.and_eq_true] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hst⟩, -⟩, -⟩, hso⟩, -⟩, -⟩, -⟩, -⟩, hsg⟩ := h5
  refine
    { input := ?_, output := ?_, align := by rw [show (laterCtx rs (laterOwn s D) R s rt k).m0 = s.data from rfl, Stop.rsp_data]; exact h3, df := df_of h4, stack := stack_of hst
      stackOwn := fun p hp ho ↦ ?_, stackGot := fun l hl i hi hp ↦ ?_, areas := fun p hp ↦ ?_, out := fun p hp ↦ ?_, buf := fun p hp ↦ ?_, outWrap := ?_, empty := fun h ↦ absurd h hcap
      got := fun p hp ↦ ?_, live := fun b hb ↦ ?_ }
  · show InputAt (InRegions D.regs) s.data.dmem (reg s.data .rdi) D.x
    rw [show reg s.data .rdi = s.reg .rdi from Stop.reg_data s .rdi]
    exact inputAt_of h1
  · show OutputAt s.data.dmem (reg s.data .rsi) (outBuf s).1 (outBuf s).2 1
    rw [hsi]
    exact outputAt_of h6 o1 o2 (noWrap_of o3) o4 o5 rfl (mappedAt_of o6) ⟨hb.1.1, mappedAt_of hb.1.2, noWrap_of hb.2⟩
  · have ho : (s.σK rs (laterOwn s D) R).own p := ho
    exact regionsApart_of hso p (hstk hp) (ownK_le ho).1.1
  · exact regionsApart_of hsg _ (hstk hp) ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (show 8 < 2 ^ 64 by decide) hi⟩
  · have h := regionsApart_of h8 p hp
    rw [inRegions_cons, inRegions_cons, not_or, not_or] at h
    refine ⟨?_, h.2.1, fun hs ↦ h.2.2 (hstk hs), hobj (inRegions_append.mpr (.inl hp))⟩
    show ¬ InRange (reg s.data .rsi) 32 p
    rw [hsi]
    exact h.1
  · have hp : InRange (s.reg .rsi) 32 p := by rw [← hsi]; exact hp
    have h := regionsApart_of h10 p ⟨_, List.mem_singleton_self _, hp⟩
    rw [inRegions_cons, not_or] at h
    exact ⟨h.1, fun hs ↦ h.2 (hstk hs), hobj (inRegions_append.mpr (.inr (inRegions_cons.mpr (.inl hp))))⟩
  · exact ⟨fun hs ↦ regionsApart_of h12 p ⟨_, List.mem_singleton_self _, hp⟩ (hstk hs), hobj (inRegions_append.mpr (.inr (inRegions_cons.mpr (.inr ⟨_, List.mem_singleton_self _, hp⟩))))⟩
  · show NoWrap (reg s.data .rsi) 32
    rw [hsi]
    exact noWrap_of o3
  · refine hgot p ?_
    rw [inRegions_append, inRegions_cons, inRegions_cons]
    rcases hp with hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl (by rw [← hsi]; exact hp))
    · exact .inr (.inr (.inl hp))
  · show Apart b.1 b.2 (rspOf s.data - BitVec.ofNat 64 ProverX64V3Clmul.Shim.frameSize - BitVec.ofNat 64 (callStack s)) (callStack s + ProverX64V3Clmul.Shim.frameSize + 8)
    rw [Stop.rsp_data, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm (callStack s)]
    exact apart_of (List.all_eq_true.mp h16 b hb)

/-- **The second call's objects are off the bytes that the process keeps** (`nextWarmEntryAfterLate`'s last premise). -/
theorem callOff_of (hl : s2.liveBV = s.liveBV) (hc : tableColdB s2 = true) (h : regionsApartB (callObjs s2 D) (keptByteRanges rs s ++ execObjs.readOnly) = true) :
    ∀ t, KeptState (laterCtx rs (laterOwn s2 D) R s2 rt k).σ₀ (s.tbs 0) scratchOff (InRegions (heldRanges rs s)) t (laterCtx rs (laterOwn s2 D) R s2 rt k).m0 →
      ∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + (laterCtx rs (laterOwn s2 D) R s2 rt k).S) 1 (InRegions D.regs) (laterCtx rs (laterOwn s2 D) R s2 rt k).buf (laterCtx rs (laterOwn s2 D) R s2 rt k).cap (laterCtx rs (laterOwn s2 D) R s2 rt k).m0 q →
        ¬ KeptByte (laterCtx rs (laterOwn s2 D) R s2 rt k).σ₀ (s.tbs 0) (InRegions (heldRanges rs s)) t q ∧ ¬ InRegions execOnly.readOnly q := fun t K q hq ↦ by
  obtain rfl := table_none K.table (wordAt_of hc)
  have a := regionsApart_of h q (callByte_in hq)
  rw [inRegions_append, not_or] at a
  have live : (s2.σK rs (laterOwn s2 D) R).live = s.liveBV.getD [] := (Eq.refl (s2.liveBV.getD []) : (s2.σK rs (laterOwn s2 D) R).live = _).trans (congrArg (·.getD []) hl)
  exact ⟨fun hk ↦ a.1 (keptByte_in live hk), fun hx ↦ a.2 (execObjs_eq ▸ hx)⟩

end

end

#guard_axioms keptState_of
#guard_axioms poolNames_of
#guard_axioms late_of
#guard_axioms between_of
#guard_axioms callerInput_of
#guard_axioms callOff_of

end ProverX64V3Clmul.Runtime.RealRun
