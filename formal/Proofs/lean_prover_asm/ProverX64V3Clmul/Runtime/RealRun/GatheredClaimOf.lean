module

public import ProverX64V3Clmul.Runtime.RealRun.BuildArgsOf
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaim
public import ProverX64V3Clmul.Runtime.SegQuiet
import ProverAsm.Layout.FillJob.Block.Buf
import ProverAsm.Heavy

/-!
# The checks of a gathered pass's claim give the premises of C4.05

For two stops `s0`, `s` (as `Stop.byWorker` shows them): `gdisp`, `gjob`, `gammaOf` are the ghosts `D`, `y`, `γ` that `GatheredClaim.lean` names, and

- `site_of`, `growOk_of`, `laneOk_of`: the job; `claimPre_of`, `still_of`: the claim; `atOctet_of`: the loop's head;
- `ghostOk_of`, `solid_of`, `lineRt_of`: the runtime's ghost state.

The runtime's invariant at the two stops is a model choice, a hypothesis here.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 LeanVM.Parameters
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.GatheredRun
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Runtime.SegQuiet (Solid)

@[expose] public section

section
variable [Kraken.Labels]

/-- The job with another message. -/
def withMsg (y : GJob) (msg : Array K) : GJob := { y with msg := msg }

/-- The job `y`, with the message's words as they are at the entry. -/
def gjob (s0 : Stop) : GJob := withMsg (gjobOf s0) (ksOf s0 (gjobOf s0).msgPtr (gjobOf s0).len).toArray

/-- `D.m`: the state at `drain`'s entry, as far as `Disp`'s regions read it. -/
noncomputable def drainData (s0 : Stop) : MachineData :=
  { s0.data with regs := { s0.data.regs with rdi := ⟨s0.pool⟩, rsp := ⟨drainRsp s0⟩ } }

/-- **The dispatch `D`.** -/
noncomputable def gdisp (R : Rec) (s0 : Stop) (rt : Runtime) (stop : MachineState → Prop) : Disp where
  rt := rt
  S := claimS
  T := s0.threadCount
  tbs := s0.tbs
  off := scratchOff
  job := poolJobOf s0
  cell := ownCell s0
  σ := s0.σP R
  lines := s0.scratches.lines
  first := 0
  m := drainData s0
  stk := stkOf s0
  mem := s0.data.dmem
  idAt := fun w ↦ s0.tbs w + addrOf workerIdDtpoffLabel
  idsOk := True
  slot := fun _ ↦ False
  priv := fun _ ↦ False
  stop := stop

/-- **The runtime's ghost state `γ`** at the loop's head. -/
def gammaOf (R : Rec) (s0 s : Stop) : Ghost := ⟨s.σP R, tokOf s0 s, fun _ ↦ False⟩

end

end

public section

theorem dataRegions_threads (s : Stop) (ts : List Thread) : ({ s with threads := ts } : Stop).dataRegions = s.dataRegions := rfl

/-- The order of the threads does not change the arriving one's state. -/
theorem byWorker_data [Kraken.Labels] {s : Stop} (h : s.byWorker.thread = s.thread) : s.byWorker.data = s.data := by
  unfold Stop.data
  rw [h, Stop.byWorker, dataRegions_threads]

section
variable [Kraken.Labels] {R : Rec} {s0 s : Stop} {rt : Runtime} {stop : MachineState → Prop} {q : BitVec 64}

/-! ## `Disp`'s sets are the regions -/

theorem drain_rdi : reg (drainData s0) .rdi = s0.pool := rfl

theorem gwp_eq (hf : fits s0.dataRegions = true) : (gdisp R s0 rt stop).wp = s0.workers := by
  show BitVec.ofNat 64 (ProverAsm.Runtime.wordOf s0.data.dmem (reg (drainData s0) .rdi + BitVec.ofNat 64 poolWorkers) 8) = _
  rw [drain_rdi, wordOf_data hf]
  rfl

theorem parker_eq (hf : fits s0.dataRegions = true) (i : Nat) : parkerOf s0.data.dmem s0.workers i = s0.threadRec i + BitVec.ofNat 64 threadParker :=
  congrArg (· + BitVec.ofNat 64 threadParker) (threadOf_eq hf i)

theorem started_mem (hf : fits s0.dataRegions = true) {i : Nat} (h0 : 0 < i) (hi : i < s0.threadCount) (h : WordAt s0.data.dmem (onceAddr s0.workers i) 4 0) :
    i ∈ (List.range s0.threadCount).filter fun i ↦ decide (0 < i) && s0.started i :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hi, by rw [started_of hf h, Bool.and_true]; exact decide_eq_true h0⟩

theorem stacks_in (h : (gdisp R s0 rt stop).Stacks q) : InRegions (stackRanges s0) q := by
  rw [stackRanges, inRegions_cons]
  rcases h with ⟨w, hw, h⟩ | h
  · exact .inr ⟨_, List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩, h⟩
  · exact .inl h

theorem id_in (h : (gdisp R s0 rt stop).Id q) : InRegions (idRanges s0) q := by
  rw [idRanges, inRegions_cons]
  rcases h with h | ⟨-, w, hw, h⟩
  · exact .inl h
  · exact .inr ⟨_, List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩, h⟩

theorem local_in (hf : fits s0.dataRegions = true) (h : (gdisp R s0 rt stop).Local q) : InRegions (localRanges s0) q := by
  rw [localRanges, inRegions_append, inRegions_append]
  rcases h with h | h | h | ⟨i, h0, hi, ho, h⟩
  · exact .inl (.inl (stacks_in h))
  · exact .inl (.inr (id_in h))
  · exact .inr (inRegions_cons.mpr (.inl h))
  · rw [gwp_eq hf] at ho h
    refine .inr (inRegions_cons.mpr (.inr ⟨_, List.mem_map.mpr ⟨i, started_mem hf h0 hi ho, rfl⟩, ?_⟩))
    rw [← parker_eq hf]
    exact h

theorem bar_in (hf : fits s0.dataRegions = true) (h : (gdisp R s0 rt stop).Barred q) : InRegions (barRanges R s0) q := by
  rw [barRanges, inRegions_append, inRegions_append, List.cons_append, inRegions_cons, inRegions_append]
  rcases h with (h | h | ⟨i, hi, h0, ho, h⟩ | h | ⟨hT, h⟩) | h
  · exact .inl (.inl (.inl h))
  · rw [gwp_eq hf] at h
    exact .inl (.inl (.inr (.inl (poolMem_in hf h))))
  · rw [gwp_eq hf] at ho h
    refine .inl (.inl (.inr (.inr ⟨_, List.mem_map.mpr ⟨i, started_mem hf h0 hi ho, rfl⟩, ?_⟩)))
    rw [← threadOf_eq hf]
    exact h
  · exact .inl (.inr ⟨_, List.mem_singleton_self _, h⟩)
  · exact .inr (by rw [ite_eq_left (show 2 ≤ s0.threadCount from hT)]; exact startMem_in h)
  · exact h.elim

omit [Kraken.Labels] in
/-- A byte that one of 8 bytes from `g` meets is one of them. -/
theorem inRange_of_one {g q : BitVec 64} {i : Nat} (hi : i < 8) (h : InRange q 1 (g + BitVec.ofNat 64 i)) : InRange g 8 q := inRange_of_eq_add hi h

theorem gotNot_in (h : ¬ GotApart q 1) : InRegions runtimeGotRanges q := by
  unfold GotApart at h
  push Not at h
  obtain ⟨l, hl, i, hi, h⟩ := h
  exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_of_one hi h⟩

theorem fix_in (h : (gdisp R s0 rt stop).Fixed q) : InRegions (fixRanges s0) q := by
  rw [fixRanges, inRegions_append, inRegions_append, inRegions_append]
  simp only [inRegions_cons]
  rcases h with (h | h | h) | h | h | ⟨w, hw, h⟩ | h | h | ⟨hT, h⟩ | h
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr (.inl h))))
  · exact .inl (.inl (.inr (inRegions_cons.mpr (.inl h))))
  · exact .inl (.inl (.inl (.inr (.inr (.inl h)))))
  · exact .inl (.inl (.inl (.inr (.inr (.inr (.inl h))))))
  · exact .inl (.inl (.inr (inRegions_cons.mpr (.inr ⟨_, List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩, h⟩))))
  · exact .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inl (.inr (gotNot_in h))
  · exact .inr (by rw [ite_eq_left (show 2 ≤ s0.threadCount from hT)]; exact threadRo_inRegions h)
  · exact h.elim

theorem line_in {i : Nat} (hi : i < s0.threadCount) (h : InRange (lineBlock (s0.scratches.lines i)).1 (lineBlock (s0.scratches.lines i)).2 q) : InRegions (lineRanges s0) q :=
  ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩

theorem cell_in {i : Nat} (hi : i < s0.threadCount) (h : InRange (scratchCell (s0.tbs i) scratchOff) scratchCellBytes q) : InRegions (cellRanges s0 s0.threadCount) q :=
  ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩

/-- **`notRtB` gives `¬ RtMem`** for each byte of the regions, and that it is data memory. -/
theorem notRt_of {rs : List (BitVec 64 × Nat)} (h : notRtB R s0 rs = true) (hq : InRegions rs q) :
    (s0.data.dmem.get? q).isSome ∧ ¬ (s0.σP R).own q ∧ ¬ RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q := by
  rw [notRtB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨r, hr, hin⟩ := id hq
  have hr' := h.1 r hr
  rw [Bool.and_eq_true] at hr'
  have hm := isSome_of_mapped (mappedAt_of hr'.1) hin
  have ho := offOwn_of hr'.2 hin
  refine ⟨hm, ho, fun hrt ↦ ?_⟩
  rcases hrt with hrt | hrt | ⟨i, hi, hrt⟩
  · exact ho hrt
  · rw [Option.isNone_iff_eq_none] at hrt
    rw [hrt] at hm
    cases hm
  · exact regionsApart_of h.2 q hq (line_in hi hrt)

/-! ## The job -/

theorem rtAt_of {S : Nat} (h : rtPreB R s S = true) (hinv : rt.Inv (s.σP R) s.data.dmem) : RtAt rt (s.σP R) s.data.dmem :=
  let h := rtPreP_of h hinv
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩

theorem entryOk_of (h : (entryParts R s0).all (·.2 ()) = true) (hinv : rt.Inv (s0.σP R) s0.data.dmem) : LocalJob.EntryOk (gdisp R s0 rt stop) := by
  simp only [entryParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8, h9⟩ := h
  have hf : fits s0.dataRegions = true := by
    simp only [rtPreB, stackB, Bool.and_eq_true] at h1
    exact h1.1.1.1.1.1.1.1.1.2.1.1.1
  refine ⟨rtAt_of h1 hinv, tlsScratch_of h2, fun q hq ↦ ?_, fun q hq hs ↦ regionsApart_of h5 q (id_in hq) (stacks_in hs), fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hq := local_in hf hq
    obtain ⟨r, hr, hin⟩ := id hq
    have hr' := List.all_eq_true.mp h3 r hr
    rw [Bool.and_eq_true] at hr'
    have ha := regionsApart_of h4 q hq
    rw [inRegions_append, inRegions_append, not_or, not_or] at ha
    refine ⟨⟨offOwn_of hr'.2 hin, ?_, fun i hi hs ↦ ?_⟩, isSome_of_mapped (mappedAt_of hr'.1) hin⟩
    · by_contra hg
      exact ha.1.1 (gotNot_in hg)
    · exact hs.elim (fun h ↦ ha.1.2 (cell_in hi h)) fun h ↦ ha.2 (line_in hi h)
  · have hq := bar_in hf hq
    have ha := regionsApart_of h6 q hq
    rw [inRegions_append, inRegions_append, not_or, not_or] at ha
    exact ⟨fun hs ↦ ha.1.1 (stacks_in hs), fun hs ↦ ha.1.2 (id_in hs), (notRt_of h7 hq).2.2, fun w hw hc ↦ ha.2 (cell_in hw hc)⟩
  · have hq := fix_in hq
    have ha := regionsApart_of h8 q hq
    rw [inRegions_append, not_or] at ha
    exact ⟨fun hs ↦ ha.1 (stacks_in hs), (notRt_of h9 hq).2.2, fun w hw hc ↦ ha.2 (cell_in hw hc)⟩

/-- `GJob.R` is `jobReads`. -/
theorem jobR_in {y : GJob} {msg : Array K} (h : (withMsg y msg).R q) : InRegions (jobReads y) q := by
  rw [jobReads, inRegions_append]
  rcases h with h | ⟨l, hl, h⟩
  · exact .inl h
  · exact .inr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, h⟩

omit [Kraken.Labels] in
theorem genv_of {y : GJob} (h : (genvParts s0 y).all (·.2 ()) = true) : GEnvAt s0.data.dmem y.env y.pass y.win y.ntt y.basep y.w y.gp y.src y.stream := by
  simp only [genvParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1, h2, h3⟩, h4⟩, h5, h6, ⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩, w8⟩⟩ := h
  refine ⟨?_, usizeAt_of h1, usizeAt_of h2, usizeAt_of h3, usizeAt_of h4, fun w hw ↦ usizeAt_of (List.all_eq_true.mp h5 w hw), bytes_of h6,
    usizeAt_of w1, usizeAt_of w2, usizeAt_of w3, usizeAt_of w4, mappedAt_of w5, noWrap_of w6, w7, mappedAt_of w8⟩
  have := usizeAt_of h0
  rwa [off, BitVec.add_zero] at this

omit [Kraken.Labels] in
/-- The words as they are at the stop are there. -/
theorem ksAt_self {a : BitVec 64} {n : Nat} (hm : mappedAtB s0 a (8 * n) = true) (hn : NoWrap a (8 * n)) : KsAt s0.data.dmem a (ksOf s0 a n) := by
  have hf := fits_of_mapped hm
  have hl : (ksOf s0 a n).length = n := by rw [ksOf, List.length_map, List.length_range]
  refine (ProverAsm.Layout.FillJob.Block.ksAt_iff (by rw [hl]; exact hn)).2 fun k hk u hu ↦ ?_
  rw [hl] at hk
  have hw : NoWrap (off a (8 * k)) (8 * [kOf s0 (off a (8 * k))].length) := noWrap_sub hn (by simp only [List.length_cons, List.length_nil]; omega)
  have hb : KsAt s0.data.dmem (off a (8 * k)) [kOf s0 (off a (8 * k))] := ⟨hw, by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact kBytes_val hf (mapped_sub (mappedAt_of hm) (by omega))⟩
  have := (ProverAsm.Layout.FillJob.Block.ksAt_iff hw).1 hb 0 Nat.one_pos u hu
  rw [Nat.mul_zero, Nat.zero_add, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [this]
  simp only [ksOf, List.getElem_map, List.getElem_range, List.getElem_cons_zero]
  rfl

theorem inv_of {y : GJob} (he : y.ev = vecPtr s0 y.ntt) (htb : y.tb = vecPtr s0 (off y.ntt 24)) (h : (invParts s0 y).all (·.2 ()) = true) :
    (withMsg y (ksOf s0 y.msgPtr y.len).toArray).Inv s0.data.dmem := by
  rw [invParts, List.all_append, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2
  obtain ⟨h2, h3, h4, h5⟩ := h2
  refine ⟨genv_of h1, by show NttAt s0.data.dmem y.ntt y.ev y.tb y.gp.D; rw [he, htb]; exact nttAt_of h2, fun t ht ↦ bytes_of (List.all_eq_true.mp h3 t ht), ?_, ?_⟩
  · show KsAt s0.data.dmem y.msgPtr (ksOf s0 y.msgPtr y.len).toArray.toList
    rw [List.toList_toArray]
    exact ksAt_self h4 (noWrap_of h5)
  · show (ksOf s0 y.msgPtr y.len).toArray.size = y.len
    rw [List.size_toArray, ksOf, List.length_map, List.length_range]

/-- **`Site`**: `y`, `D` the ghosts, `hr` the library's stack. The other hypotheses are checks of the row. -/
theorem site_of {y : GJob} (he : y.ev = vecPtr s0 y.ntt) (htb : y.tb = vecPtr s0 (off y.ntt 24)) (hr : rt.budget = claimBudget) (hinv : rt.Inv (s0.σP R) s0.data.dmem)
    (h1 : (entryParts R s0).all (·.2 ()) = true) (h2 : (poolJobOf s0).entry = Kraken.label! ProverX64V3Clmul.Ntt.RunClosure0.entryLabel) (h3 : (poolJobOf s0).data = y.env)
    (h4 : (invParts s0 y).all (·.2 ()) = true) (h5 : noWrapB y.env 32 = true) (h6 : noWrapB y.pass 193 = true) (h7 : (siteBytesParts R s0 y).all (·.2 ()) = true)
    (h8 : (mappedAtB s0 (addrOf scratchTlsIndexLabel) 16 && noWrapB (addrOf scratchTlsIndexLabel) 16 && wordAtB s0 (addrOf scratchTlsIndexLabel + 8#64) 8 0) = true)
    (h9 : gpOkB y.gp = true) (h10 : y.winLen ≤ 2 ^ 64) (h11 : winOffB s0 y = true) (h12 : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0) :
    Site (gdisp R s0 rt stop) (withMsg y (ksOf s0 y.msgPtr y.len).toArray) where
  ok := entryOk_of h1 hinv
  entry := h2
  data := h3
  inv := inv_of he htb h4
  envNw := noWrap_of h5
  passNw := noWrap_of h6
  bytes q hq := by
    simp only [siteBytesParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h7
    obtain ⟨a1, a2, a3, a4⟩ := h7
    have hf : fits s0.dataRegions = true := by
      simp only [Bool.and_eq_true] at h8
      exact fits_of_mapped h8.1.1
    have hin : InRegions (jobReads y ++ [jobWindow y]) q := inRegions_append.mpr (hq.imp jobR_in fun h ↦ ⟨_, List.mem_singleton_self _, h⟩)
    have hm := notRt_of a2 hin
    exact ⟨fun h ↦ regionsApart_of a1 q hin (local_in hf h), hm.1, hm.2.2, fun h ↦ regionsApart_of a3 q hin (bar_in hf h), fun w hw h ↦ regionsApart_of a4 q hin (cell_in hw h)⟩
  tls := by
    simp only [Bool.and_eq_true] at h8
    exact ⟨mappedAt_of h8.1.1, noWrap_of h8.1.2, wordAt_of h8.2⟩
  dtp := by
    show BitVec.ofNat 64 scratchOff = _
    rw [scratchOff, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  gpOk := by
    simp only [gpOkB, Bool.and_eq_true, decide_eq_true_eq] at h9
    exact ⟨h9.1.1, Nat.dvd_of_mod_eq_zero h9.1.2, Nat.dvd_of_mod_eq_zero h9.2⟩
  winNw := h10
  winOff q hq := by
    have ha := regionsApart_of h11 q ⟨_, List.mem_singleton_self _, hq⟩
    rw [inRegions_append, not_or] at ha
    exact ⟨fun h ↦ ha.1 (jobR_in h), fun h ↦ ha.2 (fix_in h)⟩
  cxa := h12
  room := by
    show rt.budget + 568 ≤ claimS
    rw [hr]
    decide

theorem growOk_of {y : GJob} {msg : Array K} (hr : rt.budget = claimBudget) (h1 : cellsGotB s0 = true) (h2 : y.gp.g ≤ 18) (h3 : y.need ≤ 2 ^ 61) :
    GrowOk (gdisp R s0 rt stop) (withMsg y msg) where
  room := by
    show rt.budget + 640 ≤ claimS
    rw [hr]
    decide
  cells := cellsGot_of h1
  small := h2
  fits := h3

/-! ## The bytes that stay -/

omit [Kraken.Labels] in
theorem byteAt_whole {rs : List Region} {a n : Nat} {g : Region} (h : wholeOf rs a n = some g) {i : Nat} (hi : i < n) : byteAt rs (a + i) = some (g.get (a - g.base + i)) := by
  unfold wholeOf at h
  induction rs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.find?_cons] at h
    cases hx : decide (x.base < a + n) && decide (a < x.base + x.size) with
    | true =>
      rw [hx] at h
      by_cases hw : x.base ≤ a ∧ a + n ≤ x.base + x.size
      · have h : (if x.base ≤ a ∧ a + n ≤ x.base + x.size then some x else none) = some g := h
        rw [ite_eq_left hw] at h
        cases h
        have hh : g.has (a + i) = true := by simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [byteAt, hh]
        simp only [↓reduceIte, Region.byte]
        rw [show a + i - g.base = a - g.base + i by omega]
      · have h : (if x.base ≤ a ∧ a + n ≤ x.base + x.size then some x else none) = some g := h
        rw [ite_eq_right hw] at h
        cases h
    | false =>
      rw [hx] at h
      have hh : x.has (a + i) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx
        simp only [Region.has, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      rw [byteAt, hh]
      exact ih h

omit [Kraken.Labels] in
/-- **`sameOffBy`**: a byte is the same, or `free` has its offset. -/
theorem same_of {free : Nat → Bool} {a : BitVec 64} {n : Nat} (h : sameOffBy free s0 s a n = true) {i : Nat} (hi : i < n) :
    (s.data.dmem.get? (a + BitVec.ofNat 64 i) = s0.data.dmem.get? (a + BitVec.ofNat 64 i) ∧ (s0.data.dmem.get? (a + BitVec.ofNat 64 i)).isSome) ∨ free i = true := by
  simp only [sameOffBy, Bool.and_eq_true] at h
  obtain ⟨⟨f0, f⟩, h⟩ := h
  rw [Stop.dmem_data, Stop.dmem_data, toMem_get? f, toMem_get? f0]
  split at h
  · rename_i g0 g h0 h1
    have h := allBelow_of h hi
    rw [Bool.or_eq_true, beq_iff_eq] at h
    refine h.imp_left fun h ↦ ?_
    have hb : a.toNat + i < 2 ^ 64 := by
      unfold wholeOf at h0
      split at h0
      · rename_i g' hg'
        split at h0
        · have := List.mem_of_find?_eq_some hg'
          have := of_decide_eq_true (List.all_eq_true.mp f0 _ this)
          omega
        · cases h0
      · cases h0
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt hb]
    rw [e, byteAt_whole h0 hi, byteAt_whole h1 hi, h]
    exact ⟨rfl, rfl⟩
  · have h := allBelow_of h hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact h.imp_left fun h ↦ ⟨h.2, h.1⟩

omit [Kraken.Labels] in
theorem sameBytes_of {a : BitVec 64} {n : Nat} (h : sameBytesB s0 s a n = true) {i : Nat} (hi : i < n) : s.data.dmem.get? (a + BitVec.ofNat 64 i) = s0.data.dmem.get? (a + BitVec.ofNat 64 i) :=
  ((same_of h hi).resolve_right Bool.false_ne_true).1

omit [Kraken.Labels] in
theorem sameRange_of {r : BitVec 64 × Nat} (h : sameBytesB s0 s r.1 r.2 = true) (hq : InRange r.1 r.2 q) : s.data.dmem.get? q = s0.data.dmem.get? q := by
  have := sameBytes_of h hq
  rwa [add_ofNat_sub] at this

omit [Kraken.Labels] in
/-- A byte that the claim writes is in one of its rows. -/
theorem claimRow_in {y : GJob} {msg : Array K} {c : Claim} (h : (withMsg y msg).W c q) : InRegions (claimRows y c) q := by
  obtain ⟨b, hb, rfl, h1, h2⟩ := h
  have hb : b < 8 * (y.gp.held * y.gp.numNtts) := hb
  have h1 : c.start ≤ (y.gp.firstRow + b / 8 / y.gp.numNtts) % y.gp.step / 8 := h1
  have h2 : (y.gp.firstRow + b / 8 / y.gp.numNtts) % y.gp.step / 8 < c.stop := h2
  have hi : b / 8 / y.gp.numNtts < y.gp.held := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hn : 0 < y.gp.numNtts := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hb; omega
  have hm := Nat.mod_lt (b / 8) hn
  have hd : b / 8 / y.gp.numNtts * y.gp.numNtts + b / 8 % y.gp.numNtts = b / 8 := Nat.div_add_mod' _ _
  refine ⟨_, List.mem_map.mpr ⟨b / 8 / y.gp.numNtts, List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩, ?_⟩
  have e : y.w + BitVec.ofNat 64 b = y.w + BitVec.ofNat 64 (8 * (b / 8 / y.gp.numNtts * y.gp.numNtts)) + BitVec.ofNat 64 (b - 8 * (b / 8 / y.gp.numNtts * y.gp.numNtts)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  show InRange _ (8 * y.gp.numNtts) (y.w + BitVec.ofNat 64 b)
  rw [e]
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact (Nat.mod_le _ _).trans_lt (by omega)

theorem stillMem_of {y : GJob} {msg : Array K} {c : Claim} (h : (stillMemParts s0 s y c).all (·.2 ()) = true) :
    ∀ q, (withMsg y msg).R q ∨ (withMsg y msg).W c q → s.data.dmem.get? q = s0.data.dmem.get? q := by
  simp only [stillMemParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true] at h
  intro q hq
  obtain ⟨r, hr, hin⟩ | ⟨r, hr, hin⟩ := hq.imp jobR_in claimRow_in
  · exact sameRange_of (h.1 r hr) hin
  · exact sameRange_of (h.2 r hr) hin

omit [Kraken.Labels] in
theorem frameParts_of {ws : List (Nat × BitVec 64)} (h : (framePartsOf s0 s ws).all (·.2 ()) = true) :
    (∀ w ∈ ws, WordAt s.data.dmem (fr s0.data w.1) 8 w.2.toNat) ∧ ∀ j < 8, s.data.dmem.get? (rspOf s0.data + BitVec.ofNat 64 j) = s0.data.dmem.get? (rspOf s0.data + BitVec.ofNat 64 j) := by
  rw [framePartsOf, List.all_append, List.all_map, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true] at h
  exact ⟨fun w hw ↦ wordAt_of (h.1 w hw), fun j hj ↦ sameBytes_of h.2 hj⟩

/-- `ClaimPre` at the entry. -/
theorem claimPre_of (h : (claimPreParts s0).all (·.2 ()) = true) :
    ClaimPre claimS (poolJobOf s0) (ownCell s0) (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) (claimOf s0) s0.data := by
  simp only [claimPreParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, rfl, rfl, stack_of h2, h3, fun _ _ h ↦ h, wordAt_of h4, trivial, trivial, df_of h5⟩

/-- **`Still`** at the loop's head. -/
theorem still_of {y : GJob} {msg : Array K} (h1 : (claimPreParts s0).all (·.2 ()) = true) (h2 : (stillMemParts s0 s y (claimOf s0)).all (·.2 ()) = true)
    (h3 : (framePartsOf s0 s (bodyWordsOf s0 y (claimCell s0))).all (·.2 ()) = true) : Still (gdisp R s0 rt stop) (withMsg y msg) (claimOf s0) s0.data s.data.dmem where
  pre := claimPre_of h1
  stk := (ite_eq_left rfl).symm
  mem := stillMem_of h2
  frame := ⟨(frameParts_of h3).1, (frameParts_of h3).2⟩

omit [Kraken.Labels] in
theorem scratchF_of {cell : BitVec 64} {line : BitVec 64 × Nat} {f len : Nat} (h : scratchFB s cell line f len = true) : ScratchF s.data.dmem cell line f len := by
  simp only [scratchFB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨wordAt_of h1, wordAt_of h2, wordAt_of h3, ⟨wordAt_of h4, h5⟩, ⟨_, wordAt_of h6, h7⟩, h8, noWrap_of h9, mappedAt_of h10, mappedAt_of h11, noWrap_of h12⟩

/-! ## The runtime's ghost state -/

omit [Kraken.Labels] in
theorem goneOf_spec {x : BitVec 64 × Nat} (a b : List (BitVec 64 × Nat)) (h : x ∈ a) : x ∈ b ∨ x ∈ goneOf a b := by
  induction a, b using goneOf.induct with
  | case1 b => cases h
  | case2 a ha => rw [goneOf]; exact .inr h; exact ha
  | case3 a y b ih =>
    rw [goneOf, ite_eq_left rfl]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl List.mem_cons_self
    · exact (ih h).imp_left (List.mem_cons_of_mem _)
  | case4 x' a y b hne hlt ih =>
    rw [goneOf, ite_eq_right hne, ite_eq_left hlt]
    exact (ih h).imp_left (List.mem_cons_of_mem _)
  | case5 x' a y b hne hlt ih =>
    rw [goneOf, ite_eq_right hne, ite_eq_right hlt]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr List.mem_cons_self
    · exact (ih h).imp_right (List.mem_cons_of_mem _)

omit [Kraken.Labels] in
/-- A byte of data memory is in one of the data regions. -/
theorem region_of (hf : fits s.dataRegions = true) (h : (s.data.dmem.get? q).isSome) : ∃ g ∈ s.dataRegions, InRange (BitVec.ofNat 64 g.base) g.size q ∧ NoWrap (BitVec.ofNat 64 g.base) g.size := by
  by_contra hn
  push Not at hn
  rw [Stop.dmem_data, toMem_get? hf, byteAt_none] at h
  · cases h
  intro g hg
  have hw := of_decide_eq_true (List.all_eq_true.mp hf g hg)
  by_contra hh
  rw [Bool.not_eq_false, Region.has, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hh
  have hb : (BitVec.ofNat 64 g.base).toNat = g.base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine hn g hg ?_ (by unfold NoWrap; rw [hb]; exact hw)
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb]; exact hh.1), hb]
  omega

/-- What is no memory of the runtime's: off its regions, in a live block, or in a thread's variable. -/
theorem notOwn_cases (h : ¬ (s.σP R).own q) : ¬ InRegions (s.ownRanges R) q ∨ InRegions (s.liveBV.getD []) q ∨ InRegions s.tlsRanges q := by
  by_contra hn
  push Not at hn
  exact h ⟨⟨hn.1, hn.2.1⟩, hn.2.2⟩

omit [Kraken.Labels] in
/-- A byte of data memory at `s0` in a region that `runtimeOrFreshB` takes is in one of the runtime's regions. -/
theorem runtime_of {r : BitVec 64 × Nat} (hf : fits s0.dataRegions = true) (h : runtimeOrFreshB R s0 r = true) (hq : InRange r.1 r.2 q) (hm : (s0.data.dmem.get? q).isSome) :
    InRegions (s0.ownRanges R) q := by
  obtain ⟨g, hg, hin, hnw⟩ := region_of hf hm
  simp only [runtimeOrFreshB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h.2 g hg with h' | h'
  · have h1 := inRange_toNat hnw hin
    have h2 := inRange_toNat (noWrap_of h.1) hq
    rcases apart_of h' with h' | h' <;> omega
  · exact ⟨_, h', hin⟩

/-- **`Solid`** at the loop's head. -/
theorem solid_of (hf : fits s0.dataRegions = true) (h : (solidParts R s0 s).all (·.2 ()) = true) : Solid (gdisp R s0 rt stop) (gammaOf R s0 s) s.data.dmem := by
  simp only [solidParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  intro q hm hrt
  have hown : ¬ (s0.σP R).own q := fun h ↦ hrt (.inl h)
  have hline : ¬ InRegions (lineRanges s0) q := fun ⟨r, hr, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact hrt (.inr (.inr ⟨i, List.mem_range.mp hi, hin⟩))
  have hlive : InRegions (s0.liveBV.getD []) q → InRegions (s.liveBV.getD []) q := fun ⟨b, hb, hin⟩ ↦
    (goneOf_spec _ (s.liveBV.getD []) hb).elim (fun h ↦ ⟨b, h, hin⟩) fun h ↦ absurd ⟨b, h2 b h, hin⟩ hline
  have htls : InRegions s0.tlsRanges q → InRegions s.tlsRanges q := fun ⟨b, hb, hin⟩ ↦ ⟨b, h5 b hb, hin⟩
  have hc := notOwn_cases hown
  refine ⟨?_, fun ho ↦ ?_, fun h ↦ h⟩
  · rcases hc with hc | hc | hc
    · obtain ⟨g, hg, hin, -⟩ := region_of hf hm
      exact (h1 g hg).elim (fun h ↦ absurd ⟨_, h, hin⟩ hc) fun h ↦ isSome_of_mapped (mappedAt_of h) hin
    · obtain ⟨b, hb, hin⟩ := hlive hc
      exact isSome_of_mapped (liveMapped_of (σ := s.σP R) h3 b hb).1 hin
    · obtain ⟨r, hr, hin⟩ := htls hc
      exact isSome_of_mapped (mappedAt_of (h6 r hr)) hin
  · rcases hc with hc | hc | hc
    · obtain ⟨r, hr, hin⟩ := ho.1.1
      exact hc (runtime_of hf (h4 r hr) hin hm)
    · exact ho.1.2 (hlive hc)
    · exact ho.2 (htls hc)

/-- `rtMemB` gives `RtMem` for each byte. -/
theorem rtMem_of {r : BitVec 64 × Nat} (hf : fits s0.dataRegions = true) (h : rtMemB R s0 r = true) (hq : InRange r.1 r.2 q) :
    RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q := by
  have hl : ∀ {b}, b ∈ lineRanges s0 → InRange b.1 b.2 q → RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q := fun hb hin ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact .inr (.inr ⟨i, List.mem_range.mp hi, hin⟩)
  rw [rtMemB, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · exact hl h hq
  by_cases hm : (s0.data.dmem.get? q).isSome
  · by_cases ho : (s0.σP R).own q
    · exact .inl ho
    have ha := regionsApart_of h2 q ⟨r, List.mem_singleton_self _, hq⟩
    rw [inRegions_append, not_or] at ha
    rcases notOwn_cases ho with hc | ⟨b, hb, hin⟩ | hc
    · exact absurd (runtime_of hf h1 hq hm) hc
    · by_cases hbl : b ∈ lineRanges s0
      · exact hl hbl hin
      · refine absurd ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, hin⟩ ha.1
        rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
        exact hbl
    · exact absurd hc ha.2
  · exact .inr (.inl (by rw [← Option.not_isSome, Bool.not_eq_true'] ; exact Bool.eq_false_iff.mpr hm))

/-- The token of the claim's worker is made of the runtime's memory at the dispatch. -/
theorem tokRt_of (hf : fits s0.dataRegions = true) (ht : tokOf s0 s (claimOf s0).worker = lineTok (claimLine s0 s)) (h : (lineTok (claimLine s0 s)).all (rtMemB R s0) = true) :
    ∀ q, InWords ((gammaOf R s0 s).tok (claimOf s0).worker) q → RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q := by
  rintro q ⟨b, hb, hin⟩
  have hb : b ∈ tokOf s0 s (claimOf s0).worker := hb
  rw [ht] at hb
  exact rtMem_of hf (List.all_eq_true.mp h b hb) hin

/-- **`GhostOk`** at the loop's head. -/
theorem ghostOk_of {S : Nat} (hinv : rt.Inv (s.σP R) s.data.dmem) (hT : s.threadCount = s0.threadCount) (h1 : rtPreB R s S = true) (h2 : tokLiveB s0 s = true) (h3 : tokApartB s0 s = true) :
    GhostOk rt s0.threadCount (gammaOf R s0 s) s.data.dmem := by
  simp only [tokLiveB, tokApartB, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, hT, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at h2 h3
  exact ⟨rtAt_of h1 hinv, fun w hw b hb ↦ h2 w hw b hb, fun w hw w' hw' hne b hb hb' ↦ (h3 w hw w' hw').resolve_left hne b hb hb', fun _ h ↦ h.elim⟩

end

section
variable [Host] {s0 s : Stop}

/-- **`AtOctet`** at the group 0. -/
theorem atOctet_of {y : GJob} {msg : Array K} {k : Nat} (h1 : pcB s (k + 941) = true) (h2 : s.reg .rsp = frOf s0 8) (h3 : dfB s = true) (h4 : s.reg .rax = 0#64) (h5 : s.reg .r15 = y.pass)
    (h6 : s.reg .r12 = y.ntt) (h7 : (framePartsOf s0 s (loopWordsOf s0 y (claimCell s0) (claimLine s0 s))).all (·.2 ()) = true) (h8 : bytesB s (frOf s0 23) [if y.stream then 1 else 0] = true)
    (h9 : wordAtB s (frOf s0 240) 8 0 = true) (h10 : scratchFB s (claimCell s0) (claimLine s0 s) (2 ^ 64 - 1) (claimLen s0 s) = true) :
    AtOctet k (withMsg y msg) s0.data (claimCell s0) (claimLine s0 s) (claimLen s0 s) 0 s.state where
  pc := of_decide_eq_true h1
  rsp := h2
  df := df_of h3
  rax := h4
  r15 := h5
  r12 := h6
  loop := ⟨(frameParts_of h7).1, by
    have h := bytes_of h8 0 Nat.one_pos
    rw [BitVec.add_zero] at h
    exact h, (frameParts_of h7).2⟩
  byte := wordAt_of h9
  scr := scratchF_of h10

end

end

#guard_axioms site_of
#guard_axioms still_of
#guard_axioms atOctet_of
#guard_axioms solid_of
#guard_axioms ghostOk_of
#guard_axioms tokRt_of

end ProverX64V3Clmul.Runtime.RealRun
