module

public import ProverX64V3Clmul.Runtime.RealRun.BuildArgsOf
public import ProverX64V3Clmul.Runtime.RealRun.CallImage
public import ProverX64V3Clmul.Execute.ExecOnce.ProveFirst
public import ProverAsm.Contract.Prove.LayoutFormat
import ProverAsm.Heavy

/-!
# The checks of a first call of Prove give the premises of P.05 and P.09/P.10

`callCtx R s D rt k`: the context `b` at the stop, with the runtime's state `Stop.σC`. With the checks `callB` and the runtime's invariant, a model choice:

- `callImg_eq`: `callImg` is `entryImage`; `formatObjs_eq`: `formatObjs` is `formatImage`;
- `loadedImage_of`, `processStart_of`, `proveInput_of`: the parts;
- **`legalCall_of`**: `LegalCall`; **`execOnlyAt_of`**: `ExecOnlyAt`; **`firstOff_of`**: the memory `M` is off the executor's read-only objects;
- `buildRunLink_of`, `execLink_of`, `layoutSecs_of`: the linked file. `placedList_of`: `ListPlaced`, `MorePlaced`.
- `callFrames_eq`: the frames that `Rows/P05P0910.lean` writes as numbers.

The other premises of the rows are the checks themselves: numbers, `placed_of`, `validInput_of`, and the executor's result.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowInitVtableLabel)
open ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Execute.ExecOnce (entryImage execOnly ExecLink ExecOnlyAt execOnlyAt_first proveAll_sub_entry)

public section

theorem execObjs_eq : execObjs = execOnly := by
  have h : execObjs.parts = execOnly.parts ∧ execObjs.reads = execOnly.reads ∧ execObjs.aligns = execOnly.aligns ∧ execObjs.slots = execOnly.slots := by decide +kernel
  have e : ∀ I : ObjImage, I = ⟨I.tables, I.parts, I.reads, I.aligns, I.slots, I.jumps, I.got, I.weak, I.tls, I.statics, I.onces, I.locals, I.groups⟩ := fun _ ↦ rfl
  rw [e execObjs, e execOnly, h.1, h.2.1, h.2.2.1, h.2.2.2]
  rfl

theorem callImg_eq : callImg = entryImage := congrArg proveImageAll.add execObjs_eq

theorem formatObjs_eq : formatObjs = formatImage := rfl

section
variable [Kraken.Labels] {R : Rec} {s : Stop} {D : InputDec}

theorem linkOk_of {I : ObjImage} (h : (linkParts I).all (·.2 ()) = true) : LinkOk I := by
  simp only [linkParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h4 h5 h6 h7 h8
  refine ⟨fun r hr ↦ noWrap_of (h1 r hr), fun r hr l hl i hi hin ↦ ?_, fun r hr w hw q hq hw' ↦ regionsApart_of h3 q ⟨r, hr, hq⟩ ⟨w, hw, hw'⟩, h4,
    fun a ha b hb hne ↦ apart_of ((h5 a ha b hb).resolve_left hne), fun r hr l hl ↦ apart_of (h6 r hr _ (List.mem_map.mpr ⟨l, hl, rfl⟩)),
    fun l hl r hr ↦ apart_of (h7 _ (List.mem_map.mpr ⟨l, hl, rfl⟩) r hr), fun g hg ↦ ?_⟩
  · exact regionsApart_of h2 _ ⟨r, hr, hin⟩ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩
  · have h := h8 g hg
    simp only [groupApartB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1.imp fun h hne ↦ apart_of (h hne), h.1.2.imp fun h ↦ apart_of h, fun t ht w hw ↦ apart_of (h.2 t ht w hw)⟩

theorem fileLoader_of {I : ObjImage} (h : (fileParts s I).all (·.2 ()) = true) : FileAt I s.data.dmem ∧ LoaderAt I scratchOff s.data := by
  simp only [fileParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨⟨fun t ht ↦ ⟨bytes_of (h1 t ht).1, (h1 t ht).2⟩, fun p hp ↦ bytes_of (h2 p hp), fun w hw ↦ wordAt_of (h3 w hw), fun j hj i hi ↦ ?_⟩,
    ⟨fun l hl ↦ slotBound_of (h5 l hl), fun l hl ↦ (h6 l hl).imp slotBound_of wordAt_of, fun l hl ↦ wordAt_of (h7 l hl), ?_, h8⟩⟩
  · have h := h4 j hj (j.2[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
    simp only [relWordB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, wordAt_of h.1, h.2⟩
  · unfold ScratchDtpoff scratchOff
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- No byte of a region that the check takes is the runtime's. -/
theorem offOwnC_of {r : BitVec 64 × Nat} (h : offOwnCB R s D r = true) {p : BitVec 64} (hp : InRange r.1 r.2 p) : ¬ (s.σC R D).own p := by
  rw [offOwnCB, Bool.or_eq_true] at h
  intro ho
  rcases h with h | h
  · have := notOwned_of h _ hp
    rw [add_ofNat_sub] at this
    exact this ho.1
  · exact ho.2 (inside_of h hp)

omit [Kraken.Labels] in
/-- The output's struct and buffer. -/
theorem outputAt_of {a : BitVec 64} {b : BitVec 64 × Nat} (hf : fits s.dataRegions = true) (h0 : a ≠ 0) (h8 : a.toNat % 8 = 0) (hw : NoWrap a 32) (h1 : bytesB s a (leBytes 8 b.1.toNat) = true)
    (h2 : bytesB s (a + 8#64) (leBytes 8 b.2) = true) (hb2 : b.2 = wordVal s (a + 8#64) 8) (hm : Mapped s.data.dmem a 32) (hb : b.1 ≠ 0 ∧ Mapped s.data.dmem b.1 b.2 ∧ NoWrap b.1 b.2) :
    OutputAt s.data.dmem a b.1 b.2 1 := by
  have hl : b.2 < 2 ^ 64 := hb2 ▸ wordVal_lt hf _
  refine ⟨h0, h8, ⟨Nat.le_trans (Nat.add_le_add_left (show 16 ≤ 32 by decide) _) hw, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, fun _ ↦ ⟨hb.1, Nat.mod_one _, by rw [Nat.one_mul]; exact hb.2.1, by rw [Nat.one_mul]; exact hb.2.2⟩⟩
  · match i, hi with
    | 0, _ => exact ⟨b.1.isLt, by rw [Nat.mul_zero, at', BitVec.add_zero]; exact bytes_of h1, fun _ _ ↦ trivial⟩
    | 1, _ => exact ⟨hl, bytes_of h2, fun _ _ ↦ trivial⟩
  · have := hm (16 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

omit [Kraken.Labels] in
/-- The call's objects are the regions `callObjs`. -/
theorem callByte_in {q : BitVec 64} (h : CallByte (ProverX64V3Clmul.Shim.frameSize + callStack s) 1 (InRegions D.regs) (outBuf s).1 (outBuf s).2 s.data q) :
    InRegions (callObjs s D) q := by
  rw [callObjs, inRegions_append, inRegions_cons, inRegions_cons]
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (by rwa [← Stop.reg_data]))
  · exact .inr (.inr (.inl (by rwa [Nat.one_mul] at h)))
  · exact .inr (.inr (.inr ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at h⟩))

theorem offRun_of {rs : List (BitVec 64 × Nat)} (h1 : rs.all (offOwnCB R s D) = true) (h2 : regionsApartB rs (s.liveBV.getD [] ++ callObjs s D) = true) {r : BitVec 64 × Nat} (hr : r ∈ rs)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : OffRun (s.σC R D) (ProverX64V3Clmul.Shim.frameSize + callStack s) 1 (InRegions D.regs) (outBuf s).1 (outBuf s).2 s.data q := by
  have h := regionsApart_of h2 q ⟨r, hr, hq⟩
  rw [inRegions_append, not_or] at h
  exact ⟨offOwnC_of (List.all_eq_true.mp h1 r hr) hq, fun b hb hin ↦ h.1 ⟨b, hb, hin⟩, fun hc ↦ h.2 (callByte_in hc)⟩

theorem heldApart_of {I : ObjImage} (h : (heldParts R s D I).all (·.2 ()) = true) :
    HeldApart I (s.σC R D) (s.tbs 0) (ProverX64V3Clmul.Shim.frameSize + callStack s) 1 (InRegions D.regs) (outBuf s).1 (outBuf s).2 s.data := by
  simp only [heldParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun r hr ↦ ⟨mappedAt_of (List.all_eq_true.mp h1 r hr), fun q hq ↦ offRun_of h2 h3 hr hq⟩, fun r hr ↦ ⟨mappedAt_of (List.all_eq_true.mp h4 r hr), fun q hq ↦ offRun_of h5 h6 hr hq⟩,
    fun r hr ↦ ?_, fun r hr l hl i hi hin ↦ ?_, fun r hr c hc q hq hc' ↦ regionsApart_of h8 q ⟨r, hr, hq⟩ ⟨c, hc, hc'⟩, fun a ha b hb hne q hq hq' ↦ ?_⟩
  · simp only [regionsApartB, Bool.and_eq_true, List.all_eq_true] at h7
    exact noWrap_of (h7.1 r (List.mem_append_left _ hr))
  · exact regionsApart_of h7 _ ⟨r, hr, hin⟩ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩
  · have h := List.all_eq_true.mp (List.all_eq_true.mp h9 a ha) b hb
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    exact regionsApart_of (h.resolve_left hne) q ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_singleton_self _, hq'⟩

theorem first_of {I : ObjImage} (h : (firstParts s I).all (·.2 ()) = true) : FirstState I (s.tbs 0) s.data.dmem ∧ ProcessStart (s.σC R D) (s.tbs 0) scratchOff s.data.dmem := by
  simp only [firstParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨⟨fun o ho ↦ wordAt_of (List.all_eq_true.mp h1 o ho), wordAt_of h2, stdUsable_of h3, randomStatics_of h4, wordAt_of h5, wordAt_of h6⟩, scratchAt_of h7, rfl, fun i hi ↦ ?_⟩
  show BitVec.ofNat 64 ((s.threads[i]?.map (·.fsBase)).getD 0) = 0
  rw [List.getElem?_eq_none (Nat.le_trans (of_decide_eq_true h8) hi)]
  rfl

end

section
variable [Host] {R : Rec} {s : Stop} {D : InputDec} {rt : Runtime} {k : Nat}

/-- **The context `b` at the stop.** -/
noncomputable def callCtx (R : Rec) (s : Stop) (D : InputDec) (rt : Runtime) (k : Nat) : ProverX64V3Clmul.Shim.Ctx where
  k := k
  m0 := s.data
  rt := rt
  S := callStack s
  σ₀ := s.σC R D
  buf := (outBuf s).1
  cap := (outBuf s).2

theorem callB_parts (h : callB R s D = true) : (linkParts callImg).all (·.2 ()) = true ∧ (fileParts s callImg).all (·.2 ()) = true ∧ (heldParts R s D callImg).all (·.2 ()) = true ∧
    (firstParts s callImg).all (·.2 ()) = true ∧ (inputParts R s D).all (·.2 ()) = true := by
  simpa only [callB, callParts, List.all_append, Bool.and_eq_true] using h

/-- **The loaded image.** -/
theorem loadedImage_of (h : callB R s D = true) :
    LoadedImage entryImage (s.σC R D) (s.tbs 0) scratchOff (ProverX64V3Clmul.Shim.frameSize + callStack s) 1 (InRegions D.regs) (outBuf s).1 (outBuf s).2 s.data := by
  obtain ⟨h1, h2, h3, h4, -⟩ := callB_parts h
  rw [← callImg_eq]
  exact ⟨linkOk_of h1, (fileLoader_of h2).1, (fileLoader_of h2).2, heldApart_of h3, (first_of (R := R) (D := D) h4).1⟩

theorem processStart_of (h : callB R s D = true) : ProcessStart (s.σC R D) (s.tbs 0) scratchOff s.data.dmem := (first_of (callB_parts h).2.2.2.1).2

/-- **The caller's part.** `hinv`: the runtime's invariant, a model choice. -/
theorem proveInput_of (h : callB R s D = true) (hinv : rt.Inv (s.σC R D) s.data.dmem) : ProveInput (callCtx R s D rt k) D.x (InRegions D.regs) := by
  have h := (callB_parts h).2.2.2.2
  simp only [inputParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, ⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, h3, h4, h5, ⟨h6, h6'⟩, -, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩ := h
  have hsi : reg s.data .rsi = s.reg .rsi := Stop.reg_data s .rsi
  have hstk : ∀ {p : BitVec 64}, scratchRet s.data (ProverX64V3Clmul.Shim.frameSize + callStack s) p → InRegions [callStackRange s] p := fun h ↦
    ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at h⟩
  have hgot := fun p hp ↦ gotApart_byte (regionsApart_of h15) (p := p) hp
  have hcap : (outBuf s).2 ≠ 0 := h14
  have hb := o7.resolve_left hcap
  refine
    { input := ?_, output := ?_, align := by rw [show (callCtx R s D rt k).m0 = s.data from rfl, Stop.rsp_data]; exact h3, df := df_of h4, rt := rtPreT_of h5 hinv, hole := hole_of h6 h6'
      areas := fun p hp ↦ ?_, out := fun p hp ↦ ?_, buf := fun p hp ↦ ?_, outWrap := ?_, empty := fun h ↦ absurd h hcap, got := fun p hp ↦ ?_, live := fun b hb ↦ ?_ }
  · show InputAt (InRegions D.regs) s.data.dmem (reg s.data .rdi) D.x
    rw [show reg s.data .rdi = s.reg .rdi from Stop.reg_data s .rdi]
    exact inputAt_of h1
  · show OutputAt s.data.dmem (reg s.data .rsi) (outBuf s).1 (outBuf s).2 1
    rw [hsi]
    exact outputAt_of h6 o1 o2 (noWrap_of o3) o4 o5 rfl (mappedAt_of o6) ⟨hb.1.1, mappedAt_of hb.1.2, noWrap_of hb.2⟩
  · have h := regionsApart_of h8 p hp
    rw [inRegions_cons, inRegions_cons, not_or, not_or] at h
    refine ⟨?_, h.2.1, fun hs ↦ h.2.2 (hstk hs), fun ho ↦ ?_⟩
    · show ¬ InRange (reg s.data .rsi) 32 p
      rw [hsi]
      exact h.1
    · obtain ⟨r, hr, hin⟩ := hp
      exact offOwnC_of (List.all_eq_true.mp h9 r hr) hin ho
  · have hp : InRange (s.reg .rsi) 32 p := by rw [← hsi]; exact hp
    have h := regionsApart_of h10 p ⟨_, List.mem_singleton_self _, hp⟩
    rw [inRegions_cons, not_or] at h
    exact ⟨h.1, fun hs ↦ h.2 (hstk hs), offOwnC_of h11 hp⟩
  · exact ⟨fun hs ↦ regionsApart_of h12 p ⟨_, List.mem_singleton_self _, hp⟩ (hstk hs), offOwnC_of h13 hp⟩
  · show NoWrap (reg s.data .rsi) 32
    rw [hsi]
    exact noWrap_of o3
  · refine hgot p ?_
    rw [inRegions_append, inRegions_cons, inRegions_cons]
    rcases hp with hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl (by rw [← hsi]; exact hp))
    ·       exact .inr (.inr (.inl hp))
  · show Apart b.1 b.2 (rspOf s.data - BitVec.ofNat 64 ProverX64V3Clmul.Shim.frameSize - BitVec.ofNat 64 (callStack s)) (callStack s + ProverX64V3Clmul.Shim.frameSize + 8)
    rw [Stop.rsp_data, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm (callStack s)]
    exact apart_of (List.all_eq_true.mp h16 b hb)

/-- **`LegalCall`** at the stop, with the ghosts of a first call. -/
theorem legalCall_of (h : callB R s D = true) (hinv : rt.Inv (s.σC R D) s.data.dmem) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) :
    LegalCall (callCtx R s D rt k) D.x (InMem (InRegions D.regs) s.data.dmem) (s.tbs 0) (s.tbs 0 + addrOf workerIdDtpoffLabel) scratchOff
      (OwnThread (s.tbs 0) (s.tbs 0 + addrOf workerIdDtpoffLabel) scratchOff) none := by
  have hn : NoWrap (addrOf gPowInitVtableLabel) 40 := by
    have h := (callB_parts h).2.2.2.2
    simp only [inputParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    exact noWrap_of h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact legalCall_first (b := callCtx R s D rt k) hp hn ((loadedImage_of h).mono proveAll_sub_entry) (processStart_of h) (proveInput_of h hinv)

/-- **`ExecOnlyAt`** at the stop. -/
theorem execOnlyAt_of (rt : Runtime) (h : callB R s D = true) : ExecOnlyAt (s.σC R D) (s.tbs 0) (ProverX64V3Clmul.Shim.frameSize + callStack s) 1 (InMem (InRegions D.regs) s.data.dmem) (outBuf s).1 (outBuf s).2 s.data :=
  execOnlyAt_first (b := callCtx R s D rt 0) (loadedImage_of h)

/-- `hMx`: the memory `M` of a first call is off the executor's read-only objects. -/
theorem firstOff_of (rt : Runtime) (h : callB R s D = true) : ∀ q, OwnThread (s.tbs 0) (s.tbs 0 + addrOf workerIdDtpoffLabel) scratchOff q → ¬ InRegions execOnly.readOnly q :=
  (execOnlyAt_of rt h).first_off proveImage_statics (loadedImage_of h).loader.scratch

/-! ## The linked file and the placements -/

theorem buildRunLink_of (h : linksB = true) : BuildRunLink := by
  simp only [linksB, Bool.and_eq_true, decide_eq_true_eq, regionsApartB, List.all_eq_true] at h
  exact ⟨fun r hr v hv ↦ apart_of (h.1.1.1.2 r hr v hv), h.1.1.2⟩

theorem execLink_of (h : linksB = true) : ExecLink := by
  simp only [linksB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem layoutSecs_of (h : layoutSecsB = true) : LayoutSecs callSizes callSecs prefixSec headSec writeSec := by
  simp only [layoutSecsB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hm : ∀ x ∈ [prefixSec, headSec, writeSec], x ∈ callSecs := fun x hx ↦ (List.mergeSort_perm _ _).mem_iff.mpr hx
  have ha : ∀ l : Label, Kraken.label! l = Int64.ofNat (addrOf l).toNat := fun l ↦ by
    show _ = Int64.ofBitVec (BitVec.ofNat 64 (addrOf l).toNat)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (Int64.ofBitVec_toBitVec _).symm
  exact ⟨h.1.1, hm _ (by simp), hm _ (by simp), hm _ (by simp), ha _, ha _, ha _, h.1.2, h.2, Nat.le_refl 288, Nat.le_refl 32⟩

theorem placedList_of {l : List (String × Program)} (h : (l.all fun F ↦ placedB F.2) = true) : ∀ F ∈ l, ∃ k, Placed F.2 k := fun F hF ↦ placed_of (List.all_eq_true.mp h F hF)

end

end

/-- The frames in `Rows/P05P0910.lean` (`callFrames`): of a worker of `segments::run`, of the walk, of `segments::run` and of `execute_once`. -/
theorem callFrames_eq : [ProverX64V3Clmul.Execute.SegRun.workerFrame, ProverX64V3Clmul.Execute.WalkMem.walkFrame, ProverX64V3Clmul.Execute.ExecOnce.segRunFrame, ProverX64V3Clmul.Execute.ExecOnce.frameSize] =
    [2096, 2688, 5136, 2896] := by decide

#guard_axioms legalCall_of
#guard_axioms execOnlyAt_of
#guard_axioms firstOff_of

end ProverX64V3Clmul.Runtime.RealRun
