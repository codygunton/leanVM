module

public import ProverX64V3Clmul.Runtime.RealRun.Regions

/-!
# The pool, the workers' scratches and what a dispatch reads, at a stop

The ghosts are read from the record, by a `Stop` function each:

- `T` (`Stop.threadCount`): the sum of `TOPOLOGY`'s two counts; `pool` (`Stop.pool`): `POOL`'s word; `wp` (`Stop.workers`): the word of `Pool::workers`.
- `tbs i` (`Stop.tbs`): the `i`-th thread's FS base, the arriving thread first, then in the order of creation; `off` (`scratchOff`): `SCRATCH`'s `@DTPOFF`; `cell` (`Stop.workerIdCell`): the arriving thread's
  `WORKER_ID`; `lines i`: the buffer and the capacity that the thread's `SCRATCH` holds. `Stop.scratches` has the three.
- The runtime's state (`Stop.σP`): `Stop.σ`, less the threads' thread-local variables that contracts name (`Stop.tlsRanges`), which are the program's, and with `thr i` the record of worker `i`, read from the workers' array.
  **A worker that has not started has no record there** (`Stop.startedB`): a check of `PoolLive` is then `not checked`, not `FAILS`.

**A `tls_index`** (a `…@TLSLD` label): the linker relaxed the thread-local accesses of the test programs and made none. The certified layout has these labels at the file's address `0`, so in the process at the load base,
the ELF header, whose second word is `0`. There a premise on one is checked; the real code never reads these bytes.

With one thread there is no pool, and the parts that begin with `2 ≤ T →` hold by that.

Checks: `topologyAtB`, `poolAtB`, `poolPreB`, `poolLiveB`, `tlsScratchB`, `cellsGotB`, `lateOffB`, `startReadyB`, `poolReadyB` (`PoolReady`), `rodataSafeB` (`RodataSafe`), `sharedApartB` (`SharedApart`),
`scratchPreB` (`ScratchPre`), `panicFreeB` (`PanicFree`), `regionsPB` and `regionsRoB` (`Regions`, `RegionsRo`), each with the lemma `x_of`; `rtPreP_of` gives `RtPre` for `Stop.σP`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (OffStack Regions RegionsRo InRegions RegionsApart Scratches PoolReady PoolReadyCore SharedApart ScratchPre PanicFree)

@[expose] public section

section
variable [Kraken.Labels]

/-! ## The ghosts -/

/-- `num_threads()`: `TOPOLOGY`'s two counts. -/
def Stop.threadCount (s : Stop) : Nat := wordVal s (addrOf topologyLabel) 8 + wordVal s (addrOf topologyLabel + 8#64) 8

def Stop.pool (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (addrOf poolLabel) 8)

def Stop.workers (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (s.pool + BitVec.ofNat 64 poolWorkers) 8)

def Stop.tbs (s : Stop) (i : Nat) : BitVec 64 := BitVec.ofNat 64 ((s.threads[i]?.map (·.fsBase)).getD 0)

def Stop.workerIdCell (s : Stop) : BitVec 64 := s.tbs 0 + addrOf workerIdDtpoffLabel

def scratchOff : Nat := (addrOf scratchDtpoffLabel).toNat

def Stop.scratches (s : Stop) : Scratches where
  tbs := s.tbs
  off := scratchOff
  lines := fun i ↦ let c := scratchCell (s.tbs i) scratchOff
    (BitVec.ofNat 64 (wordVal s (c + 16#64) 8), wordVal s (c + 8#64) 8)

/-- Worker `i` has set its handle. -/
def Stop.started (s : Stop) (i : Nat) : Bool := wordVal s (onceAddr s.workers i) 4 == 0

/-- All workers but the dispatcher have. -/
def Stop.startedB (s : Stop) : Bool := (List.range s.threadCount).all fun i ↦ i == 0 || s.started i

/-- Worker `i`'s handle, as the array has it. -/
def Stop.threadRec (s : Stop) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (wordVal s (s.workers + BitVec.ofNat 64 (workerBytes * i)) 8)

/-! ## The regions -/

/-- `ThreadWord tbs i`. -/
def wordRanges (s : Stop) (i : Nat) : List (BitVec 64 × Nat) :=
  (s.tbs i + addrOf workerIdDtpoffLabel, 8) :: if 0 < i then startLocals.map fun l ↦ (s.tbs i + addrOf l.1, l.2) else []

def cellRanges (s : Stop) (T : Nat) : List (BitVec 64 × Nat) := (List.range T).map fun i ↦ (scratchCell (s.tbs i) scratchOff, scratchCellBytes)

/-- The threads' thread-local variables that contracts name (`SCRATCH`, `WORKER_ID`, `startLocals`, `KEYS`), of the dispatcher too: the program's, though they lie in the C library's regions. -/
def Stop.tlsRanges (s : Stop) : List (BitVec 64 × Nat) :=
  cellRanges s s.threadCount ++ (List.range s.threadCount).flatMap fun i ↦
    [(s.tbs i + addrOf workerIdDtpoffLabel, 8), (s.tbs i + addrOf keysDtpoffLabel, 24)] ++ startLocals.map fun l ↦ (s.tbs i + addrOf l.1, l.2)

/-- `PoolMem`. -/
def poolRanges (s : Stop) : List (BitVec 64 × Nat) :=
  if 2 ≤ s.threadCount then
    [(s.pool, poolBytes), (s.workers, workerBytes * s.threadCount)] ++
      ((List.range s.threadCount).filter s.started).map fun i ↦ (s.threadRec i + BitVec.ofNat 64 threadParker, 4)
  else []

/-- **The runtime's ghost state for a stop with a pool.** -/
def Stop.σP (R : Rec) (s : Stop) : RtState where
  own := fun p ↦ (s.σ R).own p ∧ ¬ InRegions s.tlsRanges p
  live := (s.liveBV).getD []
  tls := s.tbs
  thr := fun i ↦ if i < s.threadCount ∧ s.started i = true then s.threadRec i else 0
  arg := fun _ ↦ 0

/-- The choice, for the ghosts column. -/
def Stop.poolText (R : Rec) (s : Stop) : String :=
  s!"T = {s.threadCount}, pool = {s.pool.toNat}, wp = {s.workers.toNat}, cell = {s.workerIdCell.toNat}; σ, tbs, off, lines: as Pool.lean says, {((s.liveBV).getD []).length} live blocks, {(s.ownRanges R).length} regions"

/-- `StartMem`. -/
def startRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  ((List.range s.threadCount).filter (0 < ·)).flatMap (fun i ↦ ((s.σP R).thr i, threadBytes) :: startLocals.map fun l ↦ (s.tbs i + addrOf l.1, l.2)) ++
    startStatics.map fun l ↦ (addrOf l.1, l.2)

/-- `LateMem`. -/
def lateRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  startRanges R s ++ ((List.range s.threadCount).filter (0 < ·)).map fun i ↦ (s.tbs i + addrOf workerIdDtpoffLabel, 8)

/-- `WorkerMem`. -/
def workerRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  (if 2 ≤ s.threadCount then ((List.range s.threadCount).filter fun i ↦ decide (0 < i) && s.started i).map (fun i ↦ (s.threadRec i, threadBytes)) ++ startRanges R s else []) ++
    (List.range s.threadCount).map fun i ↦ (s.tbs i + addrOf workerIdDtpoffLabel, 8)

/-- `DispatchStatics`. -/
def dispatchRanges (s : Stop) : List (BitVec 64 × Nat) := [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes), (s.workerIdCell, 8)]

def panicRange : BitVec 64 × Nat := (addrOf globalPanicCountLabel, 8)

/-! ## The checks -/

/-- No byte of the `n` from `a` is the runtime's in `Stop.σP`. -/
def offOwnB (R : Rec) (s : Stop) (r : BitVec 64 × Nat) : Bool := notOwnedB R s r.1 r.2 || insideB r.1 r.2 s.tlsRanges

def topologyAtB (s : Stop) : Bool :=
  wordAtB s (addrOf topologyLabel) 8 (wordVal s (addrOf topologyLabel) 8) && wordAtB s (addrOf topologyLabel + 8#64) 8 (wordVal s (addrOf topologyLabel + 8#64) 8) &&
    wordAtB s (addrOf topologyLabel + 16#64) 4 0 && decide (1 ≤ s.threadCount)

def noPanicB (s : Stop) : Bool := wordAtB s (addrOf globalPanicCountLabel) 8 0

def poolAtB (s : Stop) : Bool :=
  let p := s.pool; let wp := s.workers; let T := s.threadCount
  wordAtB s (addrOf poolLabel) 8 p.toNat && wordAtB s (addrOf poolLabel + 8#64) 4 0 && mappedAtB s p poolBytes && noWrapB p poolBytes &&
    wordAtB s (p + BitVec.ofNat 64 poolDispatchLock) 5 0 && wordAtB s (p + BitVec.ofNat 64 poolPanicLock) 5 0 && wordAtB s (p + BitVec.ofNat 64 poolPanicPayload) 8 0 &&
    wordAtB s (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat && wordAtB s (p + BitVec.ofNat 64 poolWorkersLen) 8 T && mappedAtB s wp (workerBytes * T) &&
    noWrapB wp (workerBytes * T) && (poolRanges s).all (fun r ↦ mappedAtB s r.1 r.2) && noPanicB s

/-- Each started worker's record is at a multiple of 8. -/
def recAlignedB (s : Stop) : Bool := (List.range s.threadCount).all fun i ↦ i == 0 || (!s.started i || decide ((s.threadRec i).toNat % 8 = 0))

def poolPreB (R : Rec) (s : Stop) : Bool :=
  let p := s.pool; let wp := s.workers; let T := s.threadCount; let c := p + BitVec.ofNat 64 poolEntry
  decide (p.toNat % 128 = 0) && decide (entryClosed ≤ wordVal s c 8) && wordAtB s c 8 (wordVal s c 8) && poolAtB s && apartB p poolBytes wp (workerBytes * T) &&
    regionsApartB (poolRanges s) (dispatchRanges s ++ [panicRange]) && regionsApartB (poolRanges s) [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)] && (poolRanges s).all (offOwnB R s) &&
    regionsApartB (poolRanges s) runtimeGotRanges && recAlignedB s &&
    (List.range T).all fun i ↦ !s.started i || (let q := s.threadRec i + BitVec.ofNat 64 threadParker
      noWrapB q 4 && regionsApartB [(q, 4)] [(p, poolBytes), (wp, workerBytes * T)])

def poolLiveB (R : Rec) (s : Stop) : Bool :=
  let L := (s.σP R).live; let a := (s.workers, workerBytes * s.threadCount)
  L.contains (s.pool, poolBytes) && L.contains a && s.startedB && recAlignedB s &&
    (List.range s.threadCount).all fun i ↦ !s.started i || (L.contains (s.threadRec i, threadBytes) && decide ((s.threadRec i, threadBytes) ≠ a))

def scratchAtB (s : Stop) (cell : BitVec 64) (line : BitVec 64 × Nat) : Bool :=
  let len := wordVal s (cell + 24#64) 8; let b := wordVal s (cell + 32#64) 1
  wordAtB s cell 8 0 && wordAtB s (cell + 8#64) 8 line.2 && wordAtB s (cell + 16#64) 8 line.1.toNat && wordAtB s (cell + 24#64) 8 len && decide (len ≤ line.2) && wordAtB s (cell + 32#64) 1 b &&
    decide (b = 0 ∨ b = 1) && decide (line.1.toNat % lineBytes = 0) && noWrapB line.1 (lineBytes * line.2) && mappedAtB s line.1 (lineBytes * line.2) && mappedAtB s cell scratchCellBytes &&
    noWrapB cell scratchCellBytes

/-- The cell and the lines of worker `i`. -/
def scratchRanges (s : Stop) (i : Nat) : List (BitVec 64 × Nat) := [(scratchCell (s.tbs i) scratchOff, scratchCellBytes), lineBlock (s.scratches.lines i)]

def tlsScratchB (R : Rec) (s : Stop) : Bool :=
  let T := s.threadCount; let L := (s.σP R).live; let cs := cellRanges s T
  (List.range T).all fun i ↦
    let c := (scratchCell (s.tbs i) scratchOff, scratchCellBytes); let l := s.scratches.lines i
    scratchAtB s c.1 l && (decide (l.2 = 0) || L.contains (lineBlock l)) && (List.range T).all (fun j ↦ i == j || regionsApartB (scratchRanges s i) (scratchRanges s j)) && offOwnB R s c &&
      regionsApartB [c] [lineBlock l] && (wordRanges s i).all (fun r ↦ mappedAtB s r.1 r.2 && offOwnB R s r) && regionsApartB (wordRanges s i) cs && regionsApartB (c :: wordRanges s i) L

def cellsGotB (s : Stop) : Bool := (List.range s.threadCount).all fun i ↦ regionsApartB ((scratchCell (s.tbs i) scratchOff, scratchCellBytes) :: wordRanges s i) runtimeGotRanges

def lateOffB (R : Rec) (s : Stop) : Bool :=
  decide (s.threadCount < 2) || regionsApartB (lateRanges R s) ([(s.pool, poolBytes), (s.workers, workerBytes * s.threadCount)] ++ dispatchRanges s ++ [panicRange])

def startReadyB (R : Rec) (s : Stop) : Bool :=
  let T := s.threadCount
  decide (T < 2) || ((startRanges R s ++ threadRoRanges).all (fun r ↦ mappedAtB s r.1 r.2) &&
    regionsApartB (startRanges R s) ((List.range T).map fun w ↦ (s.tbs w + addrOf workerIdDtpoffLabel, 8)) && threadSyms.all (fun l ↦ slotBoundB s l) &&
    wordAtB s (addrOf startVtableLabel + 24#64) 8 (addrOf startCallLabel).toNat && wordAtB s (addrOf handleVtableLabel + 32#64) 8 (addrOf handleClosureLabel).toNat &&
    threadTlsIndexes.all fun l ↦ wordAtB s (addrOf l + 8#64) 8 0)

/-- **`WorkerIdsSet`**: each started worker `i` holds `i` in its `WORKER_ID`. -/
def workerIdsSetB (s : Stop) : Bool :=
  fits s.dataRegions && (List.range s.threadCount).all fun i ↦ i == 0 || !s.started i || wordAtB s (s.tbs i + addrOf workerIdDtpoffLabel) 8 i

/-- The workers' `WORKER_ID` words, for the values column. -/
def Stop.workerIdsText (s : Stop) : String :=
  s!"WORKER_ID by worker: {(List.range s.threadCount).map fun i ↦ wordVal s (s.tbs i + addrOf workerIdDtpoffLabel) 8}; \
    started: {(List.range s.threadCount).map s.started}"

/-- **`PoolReady`.** -/
def poolReadyB (R : Rec) (s : Stop) : Bool :=
  let T := s.threadCount
  topologyAtB s && (decide (T < 2) || poolPreB R s && poolLiveB R s) && wordAtB s s.workerIdCell 8 0 && tlsScratchB R s && noWrapB s.workerIdCell 8 && mappedAtB s (addrOf poolLabel) poolStaticBytes &&
    noPanicB s && cellsGotB s && lateOffB R s &&
    (decide (T < 2) || regionsApartB (lateRanges R s) [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)] && (List.range T).all (fun i ↦ i == 0 || decide (s.tbs i ≠ 0)) &&
      regionsApartB threadRoRanges (poolRanges s ++ lateRanges R s)) && workerIdsSetB s

/-- **`RodataSafe`.** -/
def rodataSafeB (R : Rec) (s : Stop) (rs : List (BitVec 64 × Nat)) : Bool := rs.all fun r ↦ mappedAtB s r.1 r.2 && offOwnB R s r && regionsApartB [r] (poolRanges s)

/-- **`SharedApart`**, for `S` bytes of stack, the call's regions `rs`, the read-only ones `ro`. -/
def sharedApartB (R : Rec) (s : Stop) (S : Nat) (rs ro : List (BitVec 64 × Nat)) : Bool :=
  let T := s.threadCount; let stk := (s.reg .rsp - BitVec.ofNat 64 S, S + 8); let reads := poolRanges s ++ dispatchRanges s ++ [panicRange] ++ workerRanges R s
  regionsApartB (poolRanges s) (dispatchRanges s ++ [panicRange]) && noWrapB (addrOf topologyLabel) topoBytes && noWrapB (addrOf poolLabel) poolStaticBytes &&
    reads.all (offOwnB R s) && regionsApartB reads (stk :: runtimeGotRanges ++ s.scratches.regions T ++ rs) &&
    (decide (T < 2) || threadRoRanges.all (offOwnB R s) && regionsApartB threadRoRanges (stk :: runtimeGotRanges ++ s.scratches.regions T ++ rs.filter (!ro.contains ·))) && startReadyB R s

/-- **`ScratchPre`.** -/
def scratchPreB (s : Stop) (rs : List (BitVec 64 × Nat)) : Bool := regionsApartB (s.scratches.regions s.threadCount) rs

/-- **`PanicFree`.** -/
def panicFreeB (s : Stop) (S : Nat) (rs : List (BitVec 64 × Nat)) : Bool :=
  offStackRangeB s S TranscriptTier.panicCountAddr 8 && regionsApartB [(TranscriptTier.panicCountAddr, 8)] rs

/-- `Regions` for `Stop.σP`. -/
def regionsPB (R : Rec) (s : Stop) (S : Nat) (rs : List (BitVec 64 × Nat)) : Bool :=
  rs.all (fun r ↦ offStackRangeB s S r.1 r.2 && offOwnB R s r && gotApartB r.1 r.2) && decide (rs.Pairwise fun a b ↦ apartB a.1 a.2 b.1 b.2 = true)

/-- `RegionsRo` for `Stop.σP`. -/
def regionsRoB (R : Rec) (s : Stop) (S : Nat) (rs ts : List (BitVec 64 × Nat)) : Bool :=
  regionsPB R s S rs && ts.all (fun r ↦ offStackRangeB s S r.1 r.2 && offOwnB R s r && gotApartB r.1 r.2) && ts.all fun t ↦ rs.all fun r ↦ apartB t.1 t.2 r.1 r.2

end

end

public section

section
variable [Kraken.Labels] {R : Rec} {s : Stop}

omit [Kraken.Labels] in
theorem add_ofNat_sub (a p : BitVec 64) : a + BitVec.ofNat 64 (p - a).toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

omit [Kraken.Labels] in
theorem isSome_of_mapped {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n) (hp : InRange a n p) : (d.get? p).isSome := by
  have := h _ hp
  rwa [add_ofNat_sub] at this

omit [Kraken.Labels] in
theorem isSome_of_all {rs : List (BitVec 64 × Nat)} (h : (rs.all fun r ↦ mappedAtB s r.1 r.2) = true) {p : BitVec 64} (hp : InRegions rs p) : (s.data.dmem.get? p).isSome := by
  obtain ⟨r, hr, hp⟩ := hp
  exact isSome_of_mapped (mappedAt_of (List.all_eq_true.mp h r hr)) hp

theorem offOwn_of {r : BitVec 64 × Nat} (h : offOwnB R s r = true) {p : BitVec 64} (hp : InRange r.1 r.2 p) : ¬ (s.σP R).own p := by
  rw [offOwnB, Bool.or_eq_true] at h
  intro ho
  rcases h with h | h
  · have := notOwned_of h _ hp
    rw [add_ofNat_sub] at this
    exact this ho.1
  · exact ho.2 (inside_of h hp)

theorem offOwn_all {rs : List (BitVec 64 × Nat)} (h : rs.all (offOwnB R s) = true) {p : BitVec 64} (hp : InRegions rs p) : ¬ (s.σP R).own p := by
  obtain ⟨r, hr, hp⟩ := hp
  exact offOwn_of (List.all_eq_true.mp h r hr) hp

omit [Kraken.Labels] in
theorem inRegions_append {rs rs' : List (BitVec 64 × Nat)} {p : BitVec 64} : InRegions (rs ++ rs') p ↔ InRegions rs p ∨ InRegions rs' p := by
  simp only [InRegions, List.mem_append, or_and_right, exists_or]

omit [Kraken.Labels] in
theorem inRegions_cons {r : BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)} {p : BitVec 64} : InRegions (r :: rs) p ↔ InRange r.1 r.2 p ∨ InRegions rs p := by
  simp only [InRegions, List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- Regions off the runtime's slots, as `GotApart` of a byte. -/
theorem gotApart_byte {rs : List (BitVec 64 × Nat)} (h : ∀ p, InRegions rs p → ¬ InRegions runtimeGotRanges p) {p : BitVec 64} (hp : InRegions rs p) : GotApart p 1 := by
  intro l hl i hi hin
  exact h p hp ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_of_eq_add hi hin⟩

/-! ## From the sets to the regions -/

omit [Kraken.Labels] in
theorem wordAt_iff (hf : fits s.dataRegions = true) {a : BitVec 64} {n v : Nat} (h : WordAt s.data.dmem a n v) : wordVal s a n = v := (wordOf_data hf a n).symm.trans h.2

theorem started_of (hf : fits s.dataRegions = true) {i : Nat} (h : WordAt s.data.dmem (onceAddr s.workers i) 4 0) : s.started i = true := by
  rw [Stop.started, wordAt_iff hf h]; rfl

/-- **The check of `WorkerIdsSet`.** -/
theorem workerIdsSet_of (h : workerIdsSetB s = true) : WorkerIdsSet s.threadCount s.workers s.tbs s.data.dmem := by
  simp only [workerIdsSetB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  intro i h0 hi hw
  rcases h.2 i hi with (h1 | h1) | h1
  · omega
  · rw [started_of h.1 hw] at h1; cases h1
  · exact wordAt_of h1

theorem threadOf_eq (hf : fits s.dataRegions = true) (i : Nat) : threadOf s.data.dmem s.workers i = s.threadRec i := by rw [threadOf, wordOf_data hf]; rfl

theorem poolMem_in (hf : fits s.dataRegions = true) {q : BitVec 64} (h : PoolMem s.pool s.workers s.threadCount s.data.dmem q) : InRegions (poolRanges s) q := by
  obtain ⟨hT, h⟩ := h
  rw [poolRanges, ite_eq_left hT, inRegions_append, inRegions_cons, inRegions_cons]
  rcases h with h | h | ⟨i, hi, ho, h⟩
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · refine .inr ⟨_, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, started_of hf ho⟩, rfl⟩, ?_⟩
    rw [wordOf_data hf] at h
    exact h

theorem threadWord_in {i : Nat} {q : BitVec 64} (h : ThreadWord s.tbs i q) : InRegions (wordRanges s i) q := by
  rw [wordRanges, inRegions_cons]
  rcases h with h | ⟨h0, l, hl, h⟩
  · exact .inl h
  · rw [ite_eq_left h0]
    exact .inr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, h⟩

omit [Kraken.Labels] in
theorem mem_pos {T i : Nat} (h0 : 0 < i) (hi : i < T) : i ∈ (List.range T).filter (0 < ·) := List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true h0⟩

theorem startMem_in {q : BitVec 64} (h : StartMem (s.σP R) s.threadCount s.tbs q) : InRegions (startRanges R s) q := by
  rw [startRanges, inRegions_append]
  rcases h with ⟨i, h0, hi, h | ⟨l, hl, h⟩⟩ | ⟨l, hl, h⟩
  · exact .inl ⟨_, List.mem_flatMap.mpr ⟨i, mem_pos h0 hi, List.mem_cons_self ..⟩, h⟩
  · exact .inl ⟨_, List.mem_flatMap.mpr ⟨i, mem_pos h0 hi, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩, h⟩
  · exact .inr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, h⟩

theorem lateMem_in {q : BitVec 64} (h : LateMem (s.σP R) s.threadCount s.tbs q) : InRegions (lateRanges R s) q := by
  rw [lateRanges, inRegions_append]
  rcases h with h | ⟨i, h0, hi, h⟩
  · exact .inl (startMem_in h)
  · exact .inr ⟨_, List.mem_map.mpr ⟨i, mem_pos h0 hi, rfl⟩, h⟩

theorem workerMem_in (hf : fits s.dataRegions = true) {q : BitVec 64} (h : WorkerMem (s.σP R) s.workers s.threadCount s.tbs s.data.dmem q) : InRegions (workerRanges R s) q := by
  rw [workerRanges, inRegions_append]
  rcases h with ⟨i, hi, ⟨hT, h0, ho, h⟩ | h⟩ | ⟨hT, h⟩
  · rw [threadOf_eq hf] at h
    rw [ite_eq_left hT, inRegions_append]
    refine .inl (.inl ⟨_, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩, rfl⟩, h⟩)
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true h0, started_of hf ho⟩
  · exact .inr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩
  · rw [ite_eq_left hT, inRegions_append]
    exact .inl (.inr (startMem_in h))

theorem dispatchStatics_in {q : BitVec 64} (h : DispatchStatics s.workerIdCell q) : InRegions (dispatchRanges s) q := by
  rw [dispatchRanges, inRegions_cons, inRegions_cons, inRegions_cons]
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

theorem panic_in {q : BitVec 64} (h : InRange (addrOf globalPanicCountLabel) 8 q) : InRegions [panicRange] q := ⟨_, List.mem_singleton_self _, h⟩

/-! ## The checks' lemmas -/

theorem topologyAt_of (h : topologyAtB s = true) : TopologyAt s.threadCount s.data.dmem := by
  simp only [topologyAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, _, wordAt_of h.1.1.1, wordAt_of h.1.1.2, wordAt_of h.1.2, rfl, h.2⟩

theorem poolAt_of (h : poolAtB s = true) : PoolAt s.pool s.workers s.threadCount s.data.dmem := by
  simp only [poolAtB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨wordAt_of h1, wordAt_of h2, mappedAt_of h3, noWrap_of h4, wordAt_of h5, wordAt_of h6, wordAt_of h7, wordAt_of h8, wordAt_of h9, mappedAt_of h10, noWrap_of h11,
    fun q hq ↦ isSome_of_all h12 (poolMem_in (fits_of_mapped h3) hq), wordAt_of h13⟩

theorem recAligned_of (h : recAlignedB s = true) {i : Nat} (h0 : 0 < i) (hi : i < s.threadCount) (hs : s.started i = true) : (s.threadRec i).toNat % 8 = 0 := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [hs, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact this.resolve_left (by omega)

theorem poolPre_of (h : poolPreB R s = true) :
    PoolPre s.pool s.workers s.threadCount (s.tbs 0 + addrOf inTaskDtpoffLabel) s.workerIdCell (s.σP R) s.data.dmem := by
  simp only [poolPreB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, ha⟩, h10⟩ := h
  have hf : fits s.dataRegions = true := by
    simp only [wordAtB, Bool.and_eq_true] at h3
    exact fits_of_mapped h3.1
  have pin {q} (hq : PoolMem s.pool s.workers s.threadCount s.data.dmem q) := poolMem_in hf hq
  refine ⟨h1, ⟨_, h2, wordAt_of h3⟩, poolAt_of h4, apart_of h5, fun q hq ↦ ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩, fun hq ↦ ?_, fun i hi hq ↦ ?_, fun q hq ↦ offOwn_all h8 (pin hq), fun l hl i hi hq ↦ ?_,
    fun i hi ho ↦ ?_, fun i h0 hi ho ↦ parker_aligned (by rw [threadOf_eq hf]; exact recAligned_of ha h0 hi (started_of hf ho))⟩
  · exact regionsApart_of h6 q (pin hq) (inRegions_append.mpr (.inl (dispatchStatics_in hd)))
  · exact regionsApart_of h6 q (pin hq) (inRegions_append.mpr (.inr (panic_in hd)))
  · exact regionsApart_of h7 _ (pin hq) ⟨_, List.mem_singleton_self _, by simp [InRange]⟩
  · exact regionsApart_of h6 _ (pin hq) (inRegions_append.mpr (.inl (dispatchStatics_in (.inr (.inr (inRange_add (by omega) hi))))))
  · exact regionsApart_of h9 _ (pin hq) ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩
  · have := List.all_eq_true.mp h10 i (List.mem_range.mpr hi)
    rw [started_of hf ho, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    have e : parkerOf s.data.dmem s.workers i = s.threadRec i + BitVec.ofNat 64 threadParker := by rw [← threadOf_eq hf]; rfl
    rw [e]
    refine ⟨noWrap_of this.1, fun j hj ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩
    · exact regionsApart_of this.2 _ ⟨_, List.mem_singleton_self _, inRange_add (by omega) hj⟩ ⟨_, List.mem_cons_self .., hq⟩
    · exact regionsApart_of this.2 _ ⟨_, List.mem_singleton_self _, inRange_add (by omega) hj⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hq⟩

theorem poolLive_of (hf : fits s.dataRegions = true) (h : poolLiveB R s = true) : PoolLive (s.σP R) s.pool s.workers s.threadCount s.data.dmem := by
  simp only [poolLiveB, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ha⟩, h4⟩ := h
  have handle {i} (hi : i < s.threadCount) (hs : s.started i = true) := by
    have := List.all_eq_true.mp h4 i (List.mem_range.mpr hi)
    rw [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at this
    exact this
  refine ⟨h1, h2, fun i hi ho ↦ ?_, fun i h0 hi ↦ ?_⟩
  · rw [threadOf_eq hf]
    exact handle hi (started_of hf ho)
  · have hs : s.started i = true := by
      have := List.all_eq_true.mp h3 i (List.mem_range.mpr hi)
      rw [Bool.or_eq_true, beq_iff_eq] at this
      exact this.resolve_left (by omega)
    have e : (s.σP R).thr i = s.threadRec i := ite_eq_left ⟨hi, hs⟩
    rw [e]
    exact ⟨(handle hi hs).1, (handle hi hs).2, fun _ ↦ threadOf_eq hf i, recAligned_of ha h0 hi hs⟩

omit [Kraken.Labels] in
theorem scratchAt_of {cell : BitVec 64} {line : BitVec 64 × Nat} (h : scratchAtB s cell line = true) : ScratchAt s.data.dmem cell line := by
  simp only [scratchAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨wordAt_of h1, wordAt_of h2, wordAt_of h3, ⟨_, wordAt_of h4, h5⟩, ⟨_, wordAt_of h6, h7⟩, h8, noWrap_of h9, mappedAt_of h10, mappedAt_of h11, noWrap_of h12⟩

theorem inScratch_in {i : Nat} {p : BitVec 64} (h : InScratch (scratchCell (s.tbs i) scratchOff) (s.scratches.lines i) p) : InRegions (scratchRanges s i) p := by
  rw [scratchRanges, inRegions_cons, inRegions_cons]
  exact h.imp id .inl

theorem tlsScratch_of (h : tlsScratchB R s = true) :
    TlsScratch (s.σP R) s.threadCount s.scratches.tbs s.scratches.off s.scratches.lines s.data.dmem := by
  intro i hi
  have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨scratchAt_of h1, fun h0 ↦ h2.resolve_left (by omega), fun j hj hij p hp hq ↦ ?_, fun p hp ↦ ⟨offOwn_of h4 hp, fun hq ↦ ?_⟩, rfl, fun p hp ↦ ?_, fun p hp b hb hq ↦ ?_⟩
  · have := List.all_eq_true.mp h3 j (List.mem_range.mpr hj)
    rw [Bool.or_eq_true, beq_iff_eq] at this
    exact regionsApart_of (this.resolve_left hij) p (inScratch_in hp) (inScratch_in hq)
  · exact regionsApart_of h5 p ⟨_, List.mem_singleton_self _, hp⟩ ⟨_, List.mem_singleton_self _, hq⟩
  · obtain ⟨r, hr, hrp⟩ := threadWord_in hp
    have := List.all_eq_true.mp h6 r hr
    rw [Bool.and_eq_true] at this
    refine ⟨isSome_of_mapped (mappedAt_of this.1) hrp, offOwn_of this.2 hrp, fun j hj hq ↦ ?_⟩
    exact regionsApart_of h7 p ⟨r, hr, hrp⟩ ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, hq⟩
  · exact regionsApart_of h8 p (inRegions_cons.mpr (hp.imp id threadWord_in)) ⟨b, hb, hq⟩

theorem cellsGot_of (h : cellsGotB s = true) : CellsGot s.threadCount s.scratches.tbs s.scratches.off := by
  intro i hi
  have h := regionsApart_of (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  refine ⟨fun l hl j hj hin ↦ ?_, fun p hp ↦ gotApart_byte h (inRegions_cons.mpr (.inr (threadWord_in hp)))⟩
  exact h _ (inRegions_cons.mpr (.inl hin)) ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hj⟩

theorem lateOff_of (h : lateOffB R s = true) : LateOff (s.σP R) s.pool s.workers s.threadCount s.scratches.tbs s.workerIdCell := by
  intro hT q hq
  rw [lateOffB, Bool.or_eq_true, decide_eq_true_eq] at h
  have h := regionsApart_of (h.resolve_left (by omega)) q (lateMem_in hq)
  simp only [inRegions_append, inRegions_cons, not_or] at h
  exact ⟨h.1.1.1, h.1.1.2.1, fun hd ↦ h.1.2 (dispatchStatics_in hd), fun hd ↦ h.2.1 hd⟩

theorem startReady_of (h : startReadyB R s = true) : StartReady (s.σP R) s.threadCount s.scratches.tbs s.data.dmem := by
  intro hT
  rw [startReadyB, Bool.or_eq_true, decide_eq_true_eq] at h
  have h := h.resolve_left (by omega)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have w {i} (hi : i < s.threadCount) : (s.tbs i + addrOf workerIdDtpoffLabel, 8) ∈ (List.range s.threadCount).map fun w ↦ (s.tbs w + addrOf workerIdDtpoffLabel, 8) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  refine ⟨fun q hq ↦ isSome_of_all h1 (inRegions_append.mpr (hq.imp startMem_in threadRo_inRegions)), ⟨fun q hq i hi hw ↦ ?_, fun i _ hi ↦ ?_⟩, fun l hl ↦ ?_, wordAt_of h4, wordAt_of h5, fun l hl ↦ ?_⟩
  · exact regionsApart_of h2 q (startMem_in hq) ⟨_, w hi, hw⟩
  · rw [regionsApartB, Bool.and_eq_true, List.all_eq_true] at h2
    exact noWrap_of (h2.1 _ (List.mem_append_right _ (w hi)))
  · exact slotBound_of (List.all_eq_true.mp h3 l hl)
  · exact wordAt_of (List.all_eq_true.mp h6 l hl)

/-- **The check of `PoolReady`.** -/
theorem poolReady_of (h : poolReadyB R s = true) : PoolReady (s.σP R) s.threadCount s.pool s.workers s.workerIdCell s.scratches s.data.dmem := by
  simp only [poolReadyB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have hf := fits_of_mapped h6
  refine ⟨⟨topologyAt_of h1, fun hT ↦ poolPre_of (h2.resolve_left (by omega)).1, wordAt_of h3, tlsScratch_of h4, rfl, noWrap_of h5,
    fun hT ↦ poolLive_of hf (h2.resolve_left (by omega)).2, mappedAt_of h6, wordAt_of h7⟩, cellsGot_of h8, lateOff_of h9, fun hT ↦ ?_,
    workerIdsSet_of h11⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := h10.resolve_left (by omega)
  refine ⟨fun hq ↦ ?_, fun i h0 hi ↦ ?_, fun q hq ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩
  · exact regionsApart_of a1 _ (lateMem_in hq) ⟨_, List.mem_singleton_self _, by simp [InRange, Stop.scratches]⟩
  · have := List.all_eq_true.mp a2 i (List.mem_range.mpr hi)
    rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this.resolve_left (by omega)
  · exact regionsApart_of a3 q (threadRo_inRegions hq) (inRegions_append.mpr (.inl (poolMem_in hf hp)))
  · exact regionsApart_of a3 q (threadRo_inRegions hq) (inRegions_append.mpr (.inr (lateMem_in hp)))

/-- **The check of `RodataSafe`.** -/
theorem rodataSafe_of {rs : List (BitVec 64 × Nat)} (h : rodataSafeB R s rs = true) : RodataSafe (s.σP R) s.pool s.workers s.threadCount s.data.dmem rs := by
  intro r hr
  have h := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true] at h
  have hin {i} (hi : i < r.2) : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans_lt hi
  exact ⟨mappedAt_of h.1.1, fun i hi ↦ ⟨offOwn_of h.1.2 (hin hi),
    fun hp ↦ regionsApart_of h.2 _ ⟨r, List.mem_singleton_self _, hin hi⟩ (poolMem_in (fits_of_mapped h.1.1) hp)⟩⟩

/-- **The check of `SharedApart`.** -/
theorem sharedApart_of {S : Nat} {rs ro : List (BitVec 64 × Nat)} (hf : fits s.dataRegions = true) (h : sharedApartB R s S rs ro = true) :
    SharedApart (s.σP R) S s.pool s.workers s.threadCount s.workerIdCell s.scratches rs s.data ro := by
  simp only [sharedApartB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨fun q hq hd ↦ ?_, noWrap_of h2, noWrap_of h3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, startReady_of h7⟩
  · refine regionsApart_of h1 q (poolMem_in hf hq) (inRegions_append.mpr ?_)
    rcases hd with hd | hd | hd | hd
    · exact .inl (dispatchStatics_in (.inl hd))
    · exact .inl (dispatchStatics_in (.inr (.inl hd)))
    · exact .inl (dispatchStatics_in (.inr (.inr hd)))
    · exact .inr (panic_in hd)
  · have hin : InRegions (poolRanges s ++ dispatchRanges s ++ [panicRange] ++ workerRanges R s) q := by
      simp only [inRegions_append]
      rcases hq with (hq | hq | hq | hq | hq) | hq
      · exact .inl (.inl (.inl (poolMem_in hf hq)))
      · exact .inl (.inl (.inr (dispatchStatics_in (.inl hq))))
      · exact .inl (.inl (.inr (dispatchStatics_in (.inr (.inl hq)))))
      · exact .inl (.inl (.inr (dispatchStatics_in (.inr (.inr hq)))))
      · exact .inl (.inr (panic_in hq))
      · exact .inr (workerMem_in hf hq)
    have h5 := regionsApart_of h5
    have a := h5 q hin
    simp only [List.cons_append, inRegions_cons, inRegions_append, not_or] at a
    exact ⟨fun hs ↦ a.1 (by rwa [scratchRet, Stop.rsp_data] at hs), offOwn_all h4 hin,
      gotApart_byte (fun p hp hg ↦ h5 p hp (by simp only [List.cons_append, inRegions_cons, inRegions_append]; exact .inr (.inl (.inl hg)))) hin,
      fun hr ↦ (inRegions_append.mp hr).elim a.2.1.2 a.2.2⟩
  · obtain ⟨h6, h6'⟩ := h6.resolve_left (by omega)
    have hin := threadRo_inRegions hq
    have h6' := regionsApart_of h6'
    have a := h6' q hin
    simp only [List.cons_append, inRegions_cons, inRegions_append, not_or] at a
    refine ⟨fun hs ↦ a.1 (by rwa [scratchRet, Stop.rsp_data] at hs), offOwn_all h6 hin,
      gotApart_byte (fun p hp hg ↦ h6' p hp (by simp only [List.cons_append, inRegions_cons, inRegions_append]; exact .inr (.inl (.inl hg)))) hin, a.2.1.2, fun r hr hrq ↦ ?_⟩
    by_contra hro
    exact a.2.2 ⟨r, List.mem_filter.mpr ⟨hr, by simpa using hro⟩, hrq⟩

/-- **The check of `ScratchPre`.** -/
theorem scratchPre_of {rs : List (BitVec 64 × Nat)} (h : scratchPreB s rs = true) : ScratchPre s.threadCount s.scratches rs := regionsApart_of h

/-- **The check of `PanicFree`.** -/
theorem panicFree_of {S : Nat} {rs : List (BitVec 64 × Nat)} (h : panicFreeB s S rs = true) : PanicFree S rs s.data := by
  rw [panicFreeB, Bool.and_eq_true] at h
  exact ⟨offStackRange_of h.1, regionsApart_of h.2⟩

theorem offOwn_add {r : BitVec 64 × Nat} (h : offOwnB R s r = true) : ∀ i < r.2, ¬ (s.σP R).own (r.1 + BitVec.ofNat 64 i) := fun i hi ↦
  offOwn_of h <| by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans_lt hi

theorem regionsP_of {S : Nat} {rs : List (BitVec 64 × Nat)} (h : regionsPB R s S rs = true) : Regions (s.σP R) s.data S rs := by
  simp only [regionsPB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun r hr ↦ ?_, h.2.imp fun h ↦ apart_of h⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.1 r hr
  exact ⟨offStackRange_of h1, offOwn_add h2, gotApart_of h3⟩

/-- **The check of `RegionsRo`.** -/
theorem regionsRo_of {S : Nat} {rs ts : List (BitVec 64 × Nat)} (h : regionsRoB R s S rs ts = true) : RegionsRo (s.σP R) s.data S rs ts := by
  simp only [regionsRoB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨regionsP_of h.1.1, fun r hr ↦ ?_, fun t ht r hr ↦ apart_of (h.2 t ht r hr)⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.1.2 r hr
  exact ⟨offStackRange_of h1, offOwn_add h2, gotApart_of h3⟩

/-- **`rtPreB` gives `RtPre` for `Stop.σP`** too, given its invariant: it owns less. -/
theorem rtPreP_of {S : Nat} {rt : Runtime} (h : rtPreB R s S = true) (hinv : rt.Inv (s.σP R) s.data.dmem) : RtPre rt S (s.σP R) s.data := by
  simp only [rtPreB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hst⟩, hdis⟩, hmap⟩, hso⟩, hslot⟩, hgo⟩, hlg⟩, hpw⟩, hsg⟩ := h
  have hmap' := liveMapped_of (σ := s.σP R) hmap
  refine ⟨stack_of hst, hinv, ⟨?_, liveDisjoint_of (σ := s.σP R) hdis, hmap'⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro b hb i hi ho
    exact ho.1.2 ⟨b, hb, inRange_add (by have := (hmap' b hb).2.2.2.1; omega) hi⟩
  · intro p hp ho
    exact regionsApart_of hso p ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at hp⟩ ho.1.1
  · intro l hl
    have := hslot l hl
    exact ⟨wordAt_of this.1, noWrap_of this.2, fun i hi ho ↦
      regionsApart_of hgo _ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩ ho.1.1⟩
  · intro b hb l hl i hi hin
    exact regionsApart_of hlg _ ⟨b, hb, hin⟩ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩
  · exact hpw.imp fun h ↦ apart_of h
  · intro l hl i hi hs
    exact regionsApart_of hsg _ ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at hs⟩
      ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩

end

end

end ProverX64V3Clmul.Runtime.RealRun
