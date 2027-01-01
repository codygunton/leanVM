module

public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Mle.FillTab.Contract

/-!
# `fill_eq_table`'s dispatch at a stop: `DispAt`, `Disp.There`, `Area`, `AreaRo`

The dispatch's parameters `X : Disp` are read from the record, as `Pool.lean` reads the pool's: `Stop.disp`.

- `T`, `p`, `wp`, `cell`, `tbs`, `off`, `thr`, as the pool's ghosts (`Stop.threadCount`, `Stop.pool`, …); `tb = tbs 0`; `dtp = 0` (the offset word of `IN_TASK`'s `tls_index`, which the check reads); `w0 = 0`.
- `lines` is `Stop.scratches.lines`, `σ` is `Stop.σP`.

The sets of the statement (`W`, `Shared`, `Fixed`, `Bar`) are each inside a list of regions that the record gives (`dW`, `dSh`, `dFixed`, `dBar`), so that each `∀ q, … → ¬ …` is the apartness of two lists.

Checks, each with its lemma: `dispAtB` (`dispAt_of`), `thereB` (`there_of`), `areaDB`, `areaRoB` (`areaD_of`, `areaRo_of`), `stackDB` (`stackD_of`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 ProverX64V3Clmul.Runtime ProverX64V3Clmul.Mle.FillTab
open ProverAsm.Statement.Commit.X64 (OffStack Regions RegionsRo InRegions RegionsApart Scratches PoolReady)

@[expose] public section

section
variable [Kraken.Labels]

/-- The dispatch's parameters at the stop. -/
def Stop.disp (R : Rec) (s : Stop) : ProverX64V3Clmul.Mle.FillTab.Disp where
  T := s.threadCount
  p := s.pool
  wp := s.workers
  tb := s.tbs 0
  dtp := 0
  cell := s.workerIdCell
  w0 := 0
  tbs := s.tbs
  off := scratchOff
  thr := (s.σP R).thr

/-- `IN_TASK`. -/
def dIt (s : Stop) : BitVec 64 × Nat := (s.tbs 0 + addrOf inTaskDtpoffLabel, 1)

/-- The statics. -/
def dStatics : List (BitVec 64 × Nat) := [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes), panicRange]

/-- The workers' scratch lines. -/
def dLines (s : Stop) : List (BitVec 64 × Nat) := (List.range s.threadCount).map fun i ↦ lineBlock (s.scratches.lines i)

/-- `Disp.W`. -/
def dW (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := poolRanges s ++ lateRanges R s ++ [dIt s] ++ dLines s

/-- `ThreadRo` with two threads. -/
def dRoT (s : Stop) : List (BitVec 64 × Nat) := if 2 ≤ s.threadCount then threadRoRanges else []

/-- `WorkRo`. -/
def dWorkRo (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := workerRanges R s ++ dRoT s

/-- The `tls_index` of `IN_TASK`, the vtable's `call` slot, the trampoline's constant. -/
def dIdx : BitVec 64 × Nat := (addrOf inTaskTlsIndexLabel, 16)
def dVt : BitVec 64 × Nat := (vtSlot, 8)
def dConst : BitVec 64 × Nat := (addrOf ProverAsm.Runtime.fillConst, 32)

/-- The workers' `SCRATCH` cells. -/
def dCells (s : Stop) : List (BitVec 64 × Nat) := (List.range s.threadCount).map fun i ↦ (scratchCell (s.tbs i) scratchOff, scratchCellBytes)

/-- `Disp.Shared`, without the cells, in two parts. -/
def dShA (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := dW R s ++ dStatics ++ [dIt s, (s.workerIdCell, 8), dIdx]
def dShB (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := [dVt, dConst] ++ dWorkRo R s

/-- `Disp.Shared`. -/
def dSh (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := dShA R s ++ dCells s ++ dShB R s

/-- `Disp.Fixed`. -/
def dFixed (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  poolRanges s ++ [dIt s] ++ dStatics ++ [(s.workerIdCell, 8), dIdx] ++ dCells s ++ [dVt, dConst] ++ dWorkRo R s

/-- The records of the started workers, and what a start writes: `Disp.Bar`. -/
def dBar (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  poolRanges s ++ ((List.range s.threadCount).filter fun i ↦ decide (0 < i) && s.started i).map (fun i ↦ (s.threadRec i, threadBytes)) ++
    (if 2 ≤ s.threadCount then startRanges R s else [])

/-- The workers' `WORKER_ID` words. -/
def dIds (s : Stop) : List (BitVec 64 × Nat) := (List.range s.threadCount).map fun i ↦ (s.tbs i + addrOf workerIdDtpoffLabel, 8)

/-- **`DispAt`** at the stop, for `Stop.disp`, `Stop.σP` and `Stop.scratches.lines`. -/
def dispAtB (R : Rec) (s : Stop) : Bool :=
  let T := s.threadCount; let cell := s.workerIdCell
  -- pub
  topologyAtB s && wordAtB s (dIt s).1 1 0 && wordAtB s cell 8 0 && noWrapB (addrOf topologyLabel) topoBytes && noWrapB (addrOf poolLabel) poolStaticBytes &&
    noWrapB (addrOf globalPanicCountLabel) 8 && regionsApartB [dIt s] dStatics && regionsApartB [dIt s] [(cell, 8)] && offOwnB R s (dIt s) && gotApartB (dIt s).1 1 &&
  -- pool, tls, tlsIdx
  (decide (T < 2) || poolPreB R s) && tlsScratchB R s && wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0 && mappedAtB s (addrOf inTaskTlsIndexLabel) 16 &&
    noWrapB (addrOf inTaskTlsIndexLabel) 16 &&
  -- vt, const
  wordAtB s vtSlot 8 (Kraken.label! ProverAsm.Runtime.fillTrampoline).toBitVec.toNat && noWrapB (addrOf vtLabel) (vtableCall + 8) &&
    wordAtB s dConst.1 32 ProverAsm.Runtime.fillConstWord && decide (dConst.1.toNat % 32 = 0) && noWrapB dConst.1 32 &&
  -- own, mapped, apart, linesApart
  (dSh R s).all (offOwnB R s) && regionsApartB (dShA R s ++ dShB R s) runtimeGotRanges && (dSh R s).all (fun r ↦ mappedAtB s r.1 r.2) &&
    regionsApartB (dW R s) (dStatics ++ [(cell, 8), dIdx] ++ dCells s ++ [dVt, dConst]) && regionsApartB (dLines s) (dFixed R s) &&
  -- constCell, cellsGot, constWork, cellsApart, ids, itLate
  regionsApartB [dConst] (dCells s) && cellsGotB s && regionsApartB [dConst] (workerRanges R s) &&
    regionsApartB (dCells s) (dStatics ++ [dIt s, (cell, 8), dVt] ++ workerRanges R s) && regionsApartB (dBar R s) (dIds s) &&
    (decide (T < 2) || regionsApartB (lateRanges R s) [dIt s])

/-- **`Disp.There`** at the stop (with two threads or more). -/
def thereB (R : Rec) (s : Stop) : Bool :=
  decide (s.threadCount < 2) || (poolReadyB R s && startReadyB R s && regionsApartB threadRoRanges [dIt s] && regionsApartB (dCells s) threadRoRanges &&
    regionsApartB [dConst] (dStatics ++ [(s.workerIdCell, 8)]))

/-- `Area S σ X lines m a n` at the stop. -/
def areaDB (R : Rec) (s : Stop) (S : Nat) (a : BitVec 64) (n : Nat) : Bool :=
  decide (n < 2 ^ 64) && mappedAtB s a n && noWrapB a n && offStackB s S [(a, n)] && gotApartB a n && offOwnB R s (a, n) && regionsApartB [(a, n)] (dSh R s)

/-- `AreaRo S σ X lines m a n` at the stop. -/
def areaRoB (R : Rec) (s : Stop) (S : Nat) (a : BitVec 64) (n : Nat) : Bool :=
  decide (n < 2 ^ 64) && mappedAtB s a n && noWrapB a n && offStackB s S [(a, n)] && gotApartB a n && offOwnB R s (a, n) && regionsApartB [(a, n)] (dW R s)

/-- `∀ q, scratchRet m S q → ¬ Shared q`. -/
def stackDB (R : Rec) (s : Stop) (S : Nat) : Bool := offStackB s S (dSh R s)

end

end


public section

section
variable [Kraken.Labels] {R : Rec} {s : Stop}

omit [Kraken.Labels] in
theorem inR_mem {r : BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)} {q : BitVec 64} (hr : r ∈ rs) (h : InRange r.1 r.2 q) : InRegions rs q := ⟨r, hr, h⟩

theorem disp_it (R : Rec) (s : Stop) : (s.disp R).it = (dIt s).1 := by
  simp [Disp.it, Stop.disp, dIt]

theorem startMem_thr {σ σ' : RtState} (h : σ.thr = σ'.thr) {T : Nat} {tbs : Nat → BitVec 64} {q : BitVec 64} (hq : StartMem σ T tbs q) : StartMem σ' T tbs q := by
  simpa only [StartMem, h] using hq

theorem lateMem_thr {σ σ' : RtState} (h : σ.thr = σ'.thr) {T : Nat} {tbs : Nat → BitVec 64} {q : BitVec 64} (hq : LateMem σ T tbs q) : LateMem σ' T tbs q := by
  simpa only [LateMem, StartMem, h] using hq

theorem workerMem_thr {σ σ' : RtState} (h : σ.thr = σ'.thr) {wp : BitVec 64} {T : Nat} {tbs : Nat → BitVec 64} {d : DataMem} {q : BitVec 64}
    (hq : WorkerMem σ wp T tbs d q) : WorkerMem σ' wp T tbs d q := by
  simpa only [WorkerMem, StartMem, h] using hq

theorem statics_in {q : BitVec 64} (h : Statics q) : InRegions dStatics q := by
  unfold dStatics
  rcases h with h | h | h
  · exact inR_mem (List.mem_cons_self ..) h
  · exact inR_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h
  · exact inR_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) h

theorem late_in {q : BitVec 64} (h : (s.disp R).Late q) : InRegions (lateRanges R s) q := lateMem_in (lateMem_thr rfl h)

theorem w_in (hf : fits s.dataRegions = true) {q : BitVec 64} (h : (s.disp R).W s.scratches.lines s.data.dmem q) : InRegions (dW R s) q := by
  unfold dW
  simp only [inRegions_append]
  rcases h with ⟨hT, h | h⟩ | h | ⟨i, hi, h⟩
  · exact .inl (.inl (.inl (poolMem_in hf h)))
  · exact .inl (.inl (.inr (late_in h)))
  · exact .inl (.inr (inR_mem (List.mem_singleton_self _) (by rw [← disp_it R s]; exact h)))
  · exact .inr (inR_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) h)

theorem workRo_in (hf : fits s.dataRegions = true) {q : BitVec 64} (h : (s.disp R).WorkRo s.data.dmem q) : InRegions (dWorkRo R s) q := by
  unfold dWorkRo dRoT
  simp only [inRegions_append]
  rcases h with h | ⟨hT, h⟩
  · exact .inl (workerMem_in hf (workerMem_thr rfl h))
  · have hT' : 2 ≤ s.threadCount := hT
    rw [ite_eq_left hT']
    exact .inr (threadRo_inRegions h)

theorem shared_in (hf : fits s.dataRegions = true) {q : BitVec 64} (h : (s.disp R).Shared s.scratches.lines s.data.dmem q) : InRegions (dSh R s) q := by
  unfold dSh dShA dShB
  simp only [inRegions_append, inRegions_cons]
  rcases h with h | h | h | ⟨i, hi, h⟩ | h | h | h
  · exact .inl (.inl (.inl (.inl (w_in hf h))))
  · rcases h with h | h | h
    · exact .inl (.inl (.inl (.inr (statics_in h))))
    · exact .inl (.inl (.inr (.inl (by rw [← disp_it R s]; exact h))))
    · exact .inl (.inl (.inr (.inr (.inl h))))
  · exact .inl (.inl (.inr (.inr (.inr (.inl h)))))
  · exact .inl (.inr (inR_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) h))
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr (.inl h)))
  · exact .inr (.inr (workRo_in hf h))

theorem fixed_in (hf : fits s.dataRegions = true) {q : BitVec 64} (h : (s.disp R).Fixed s.data.dmem q) : InRegions (dFixed R s) q := by
  unfold dFixed
  simp only [inRegions_append, inRegions_cons]
  rcases h with ⟨hT, h⟩ | h | h | h | ⟨i, hi, h⟩ | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl (poolMem_in hf h))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl (by rw [← disp_it R s]; exact h)))))))
  · rcases h with h | h | h
    · exact .inl (.inl (.inl (.inl (.inr (statics_in h)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl (by rw [← disp_it R s]; exact h)))))))
    · exact .inl (.inl (.inl (.inr (.inl h))))
  · exact .inl (.inl (.inl (.inr (.inr (.inl h)))))
  · exact .inl (.inl (.inr (inR_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) h)))
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inr (workRo_in hf h)

theorem dBar_in (hf : fits s.dataRegions = true) {q : BitVec 64} (h : (s.disp R).Bar s.data.dmem q) : InRegions (dBar R s) q := by
  unfold dBar
  simp only [inRegions_append]
  rcases h with h | ⟨i, hi, hT, h0, ho, h⟩ | ⟨hT, h⟩
  · exact .inl (.inl (poolMem_in hf h))
  · rw [show (s.disp R).wp = s.workers from rfl] at h ho
    rw [threadOf_eq hf] at h
    refine .inl (.inr ⟨_, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩, rfl⟩, h⟩)
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true h0, started_of hf ho⟩
  · have hT' : 2 ≤ s.threadCount := hT
    rw [ite_eq_left hT']
    exact .inr (startMem_in (startMem_thr rfl h))

/-! ## `DispAt` -/

omit [Kraken.Labels] in
theorem inRange_self' (a : BitVec 64) {n : Nat} (hn : 0 < n) : InRange a n a := by
  unfold InRange
  simpa using hn

/-- A byte that is in none of the static ranges: `DispAt.apart`. -/
theorem dispApart_of {q : BitVec 64} (a : ∀ r ∈ dStatics ++ [(s.workerIdCell, 8), dIdx] ++ dCells s ++ [dVt, dConst], ¬ InRange r.1 r.2 q) :
    ¬ Statics q ∧ ¬ InRange (s.disp R).cell 8 q ∧ ¬ InRange (addrOf inTaskTlsIndexLabel) 16 q ∧
      (∀ i < (s.disp R).T, ¬ InRange (scratchCell ((s.disp R).tbs i) (s.disp R).off) scratchCellBytes q) ∧
      ¬ InRange vtSlot 8 q ∧ ¬ InRange (addrOf fillConst) 32 q := by
  refine ⟨fun hs ↦ ?_, fun hc ↦ a (s.workerIdCell, 8) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))) hc,
    fun hc ↦ a dIdx (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))) hc,
    fun i hi hc ↦ a _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))) hc,
    fun hc ↦ a dVt (List.mem_append_right _ (List.mem_cons_self ..)) hc,
    fun hc ↦ a dConst (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) hc⟩
  obtain ⟨r, hr, hq'⟩ := statics_in hs
  exact a r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))) hq'

/-- A byte that is in none of the ranges the dispatch reads or a worker owns: `DispAt.cellsApart`. -/
theorem dispCellsApart_of (hf : fits s.dataRegions = true) {q : BitVec 64}
    (a : ∀ r ∈ dStatics ++ [dIt s, (s.workerIdCell, 8), dVt] ++ workerRanges R s, ¬ InRange r.1 r.2 q) :
    ¬ PubBytes (s.disp R).it (s.disp R).cell q ∧ ¬ InRange vtSlot 8 q ∧ ¬ (s.disp R).Work s.data.dmem q := by
  refine ⟨fun hp ↦ ?_, fun hv ↦ a dVt (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))) hv, fun hw ↦ ?_⟩
  · rcases hp with hp | hp | hp
    · obtain ⟨r, hr, hq'⟩ := statics_in hp
      exact a r (List.mem_append_left _ (List.mem_append_left _ hr)) hq'
    · exact a (dIt s) (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))) (by rw [← disp_it R s]; exact hp)
    · exact a (s.workerIdCell, 8) (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) hp
  · obtain ⟨r, hr, hq'⟩ := workerMem_in hf (workerMem_thr rfl hw)
    exact a r (List.mem_append_right _ hr) hq'

theorem dispAt_of (hf : fits s.dataRegions = true) (h : dispAtB R s = true) :
    DispAt (s.disp R) (s.σP R) s.scratches.lines s.data.dmem := by
  simp only [dispAtB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩ := h
  have hT1 : 1 ≤ s.threadCount := by
    simp only [topologyAtB, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.2
  have cm {i : Nat} (hi : i < s.threadCount) : (scratchCell (s.tbs i) scratchOff, scratchCellBytes) ∈ dCells s :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have itm : dIt s ∈ [dIt s] := List.mem_singleton_self _
  have itS : InRange (dIt s).1 (dIt s).2 (dIt s).1 := inRange_self' _ (by simp [dIt])
  refine
    { pub := ⟨topologyAt_of h1, ?_, wordAt_of h3, hT1, noWrap_of h4, noWrap_of h5, noWrap_of h6, ?_, ?_, ?_, ?_⟩
      pool := ?_
      tls := tlsScratch_of h12
      tlsIdx := ⟨wordAt_of h13, mappedAt_of h14, noWrap_of h15⟩
      vt := ⟨wordAt_of h16, noWrap_of h17⟩
      const := ⟨wordAt_of h18, h19, noWrap_of h20⟩
      own := ?_
      mapped := fun q hq ↦ isSome_of_all (List.all_eq_true.mpr h23) (shared_in hf hq)
      apart := ?_
      linesApart := ?_
      constCell := ?_
      cellsGot := cellsGot_of h27
      thr := rfl
      w0E := rfl
      cellE := rfl
      constWork := ?_
      cellsApart := ?_
      ids := ?_
      itLate := ?_ }
  · rw [disp_it]; exact wordAt_of h2
  · intro hs
    rw [disp_it] at hs
    exact regionsApart_of h7 _ ⟨_, itm, itS⟩ (statics_in hs)
  · intro hc
    rw [disp_it] at hc
    exact regionsApart_of h8 _ ⟨_, itm, itS⟩ ⟨_, List.mem_singleton_self _, hc⟩
  · rw [disp_it]
    exact offOwn_of h9 itS
  · rw [disp_it]
    exact gotApart_of h10
  · intro hT
    have := poolPre_of (h11.resolve_left (by show ¬ s.threadCount < 2; have : 2 ≤ s.threadCount := hT; omega))
    rw [disp_it]
    exact this
  · intro q hq
    have hin := shared_in hf hq
    refine ⟨offOwn_all (List.all_eq_true.mpr h21) hin, fun hc ↦ ?_⟩
    have hin' : InRegions (dShA R s ++ dShB R s) q := by
      unfold dSh at hin
      simp only [inRegions_append] at hin ⊢
      rcases hin with (h | h) | h
      · exact .inl h
      · exfalso
        obtain ⟨r, hr, hq'⟩ := h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
        exact hc i (List.mem_range.mp hi) hq'
      · exact .inr h
    exact gotApart_byte (fun p hp hg ↦ regionsApart_of h22 p hp hg) hin'
  · intro q hq
    have hw := w_in hf hq
    exact dispApart_of fun r hr hq' ↦ regionsApart_of h24 q hw ⟨r, hr, hq'⟩
  · intro i hi q hq hfx
    exact regionsApart_of h25 q ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hq⟩ (fixed_in hf hfx)
  · intro i hi j hj hc
    exact regionsApart_of h26 _ ⟨dConst, List.mem_singleton_self _, inRange_add (by show 32 < 2 ^ 64; decide) hj⟩ ⟨_, cm hi, hc⟩
  · intro j hj hw
    exact regionsApart_of h28 _ ⟨dConst, List.mem_singleton_self _, inRange_add (by show 32 < 2 ^ 64; decide) hj⟩ (workerMem_in hf (workerMem_thr rfl hw))
  · intro i hi q hq
    exact dispCellsApart_of hf fun r hr hq' ↦ regionsApart_of h29 q ⟨_, cm hi, hq⟩ ⟨r, hr, hq'⟩
  · intro q hq i hi hc
    exact regionsApart_of h30 q (dBar_in hf hq) ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hc⟩
  · intro hT hl
    exact regionsApart_of (h31.resolve_left (by show ¬ s.threadCount < 2; have : 2 ≤ s.threadCount := hT; omega)) _ (late_in hl) ⟨_, itm, by rw [disp_it]; exact itS⟩

/-! ## `There`, the areas, the stack -/

theorem there_of (h : thereB R s = true) (hT : 2 ≤ s.threadCount) : (s.disp R).There (s.σP R) s.scratches.lines s.data.dmem := by
  simp only [thereB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h.resolve_left (by omega)
  have itm : dIt s ∈ [dIt s] := List.mem_singleton_self _
  have itS : InRange (dIt s).1 (dIt s).2 (dIt s).1 := inRange_self' _ (by simp [dIt])
  refine ⟨by simp [Disp.it, Stop.disp], poolReady_of h1, startReady_of h2, ?_, fun i hi q hq hr ↦ ?_, fun q hq ↦ ⟨fun hs ↦ ?_, fun hc ↦ ?_⟩⟩
  · intro hr
    rw [disp_it] at hr
    exact regionsApart_of h3 _ (threadRo_inRegions hr) ⟨_, itm, itS⟩
  · exact regionsApart_of h4 q ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hq⟩ (threadRo_inRegions hr)
  · exact regionsApart_of h5 q ⟨dConst, List.mem_singleton_self _, hq⟩ (inRegions_append.mpr (.inl (statics_in hs)))
  · exact regionsApart_of h5 q ⟨dConst, List.mem_singleton_self _, hq⟩
      (inRegions_append.mpr (.inr ⟨(s.workerIdCell, 8), List.mem_singleton_self _, hc⟩))

theorem areaD_of (hf : fits s.dataRegions = true) {S : Nat} {a : BitVec 64} {n : Nat} (h : areaDB R s S a n = true) :
    Area S (s.σP R) (s.disp R) s.scratches.lines s.data a n := by
  simp only [areaDB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hin {i : Nat} (hi : i < n) : InRegions [(a, n)] (a + BitVec.ofNat 64 i) := ⟨_, List.mem_singleton_self _, inRange_add h0 hi⟩
  exact ⟨mappedAt_of h1, noWrap_of h2, fun i hi ↦ offStack_of h3 _ (hin hi), gotApart_of h4,
    fun i hi ↦ ⟨offOwn_of h5 (inRange_add h0 hi), fun hs ↦ regionsApart_of h6 _ (hin hi) (shared_in hf hs)⟩⟩

theorem areaRo_of (hf : fits s.dataRegions = true) {S : Nat} {a : BitVec 64} {n : Nat} (h : areaRoB R s S a n = true) :
    AreaRo S (s.σP R) (s.disp R) s.scratches.lines s.data a n := by
  simp only [areaRoB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hin {i : Nat} (hi : i < n) : InRegions [(a, n)] (a + BitVec.ofNat 64 i) := ⟨_, List.mem_singleton_self _, inRange_add h0 hi⟩
  exact ⟨mappedAt_of h1, noWrap_of h2, fun i hi ↦ offStack_of h3 _ (hin hi), gotApart_of h4,
    fun i hi ↦ ⟨offOwn_of h5 (inRange_add h0 hi), fun hs ↦ regionsApart_of h6 _ (hin hi) (w_in hf hs)⟩⟩

theorem stackD_of (hf : fits s.dataRegions = true) {S : Nat} (h : stackDB R s S = true) :
    ∀ q, scratchRet s.data S q → ¬ (s.disp R).Shared s.scratches.lines s.data.dmem q :=
  fun q hs hsh ↦ offStack_of h q (shared_in hf hsh) hs

end

end

end ProverX64V3Clmul.Runtime.RealRun
