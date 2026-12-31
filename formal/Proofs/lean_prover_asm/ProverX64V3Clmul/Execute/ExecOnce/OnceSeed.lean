module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceReal
public import ProverX64V3Clmul.Execute.ExecOnce.EntrySeed
import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OncePost
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Model.End.ReprBare
import ProverAsm.Model.End.WitnessName
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the entry to the interpreter's precondition, for the pinned layout

The program and the witness are laid out as the pinned build does (`shimRepr`); the caller's `Vec<Lanes>` has length `0` and any buffer.

- `elems_same`: the witness's elements' blocks depend on the elements' bytes and blocks only;
- `ExecuteOncePre.vecHdr`: the `Vec`'s header, its block the buffer `onceBuf`;
- `entrySeg_blocks`: `EntrySeg`, the witness's columns in the blocks `wb`;
- **`seed_run`**: from the entry to the call of `segments::run` or `walk::<Mem>`, with its precondition at the real
  runtime and `CallShare`, or a stop;
- `entryWr_heap`: what the function may write is what the caller lets it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_name callRepr_bare)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input ValidInput SliceAt)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute
open ProverAsm.Model.End
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open LeanVM.Parameters (E)

public section

/-- **The elements' blocks** are the same in a memory with the same bytes in the elements and in these blocks. -/
theorem elems_same [CallShape] {d d' : DataMem} {w : BitVec 64} {wit : List (String × List (List E))}
    (h : SliceAt 48 8 callRepr.witnessElem d w.toNat wit)
    (hs : ∀ i < wit.length, ∀ b ∈ (w + BitVec.ofNat 64 (48 * i), 48) :: elemBlocks d (w + BitVec.ofNat 64 (48 * i)),
      ∀ j < b.2, d'.get? (b.1 + BitVec.ofNat 64 j) = d.get? (b.1 + BitVec.ofNat 64 j)) :
    elemsBlocks d' w 0 wit.length = elemsBlocks d w 0 wit.length := by
  unfold elemsBlocks
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun j hj ↦ ?_]
  have hj' : j < wit.length := by
    have := (List.mem_range'_1.mp hj).2
    omega
  exact ProverAsm.Model.End.Repr.elemBlocks_congr (elem_at h hj') (hs j hj')

variable [Host] {V : ExecVocab} {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem}
  {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {rt : Runtime} {S n : Nat} {H : BitVec 64 → Prop}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {k St Sp Sd : Nat}
  {Stp Cs : MachineState → Prop}

/-- The caller's buffer, from the header of the `Vec`. -/
theorem onceBuf_hdr {hk : VecHdr} {n : Nat} (h : VecHdrAt m.dmem (reg m .r9) hk n) : hk.block lanesBytes = onceBuf m := by
  obtain ⟨f0, f1, -⟩ := fieldOf_hdr h
  unfold onceBuf vecBlock VecHdr.block
  rw [f0, f1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  by_cases h0 : hk.cap = 0
  · rw [ite_eq_left h0, h0]
    rfl
  · rw [ite_eq_right h0, ite_eq_right fun e ↦ h0 (BitVec.eq_of_toNat_eq (by
      have : lanesBytes = 200 := rfl
      show hk.cap.toNat = 0
      omega))]

/-- **The header of the caller's `Vec`** at the entry. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.vecHdr {PR : ProgramRepr} (h : ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg m) :
    ∃ hk : VecHdr, VecHdrAt m.dmem (reg m .r9) hk 0 ∧ hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0 := by
  have hmp : Mapped m.dmem (reg m .r9) 24 := (h.objs (reg m .r9, 24) (by simp [onceWr])).1
  have word : ∀ j < 3, WordAt m.dmem (reg m .r9 + BitVec.ofNat 64 (8 * j)) 8 (fieldOf m.dmem (reg m .r9) j) := fun j hj ↦
    ⟨fun i hi ↦ by rw [ProverAsm.Runtime.add_ofNat_add]; exact hmp _ (by omega), rfl⟩
  have w0 := word 0 (by decide)
  have w1 := word 1 (by decide)
  have w2 := word 2 (by decide)
  have hcp := h.cap
  have e0 : (BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 0)).toNat = fieldOf m.dmem (reg m .r9) 0 := by
    rw [BitVec.toNat_ofNat]
    omega
  have e1 : (BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 1)).toNat = fieldOf m.dmem (reg m .r9) 1 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (wordOf_lt_pow m.dmem _ 8)
  rw [Nat.mul_zero, show reg m .r9 + BitVec.ofNat 64 0 = reg m .r9 from BitVec.add_zero _] at w0
  rw [h.len0] at w2
  exact ⟨⟨BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 0), BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 1)⟩,
    ⟨by rw [e0]; exact w0, by rw [e1]; exact w1, w2, Nat.zero_le _⟩, h.ptr⟩

/-- **What the calls take of the entry**, the witness's columns in the blocks `wb`. `hwl`: these blocks are live, none of the shared memory's and
none the `Vec`'s buffer. -/
theorem entrySeg_blocks [CallShape] {wb : List Region} (h : ExecuteOncePre V Z σ0 m0 callRepr rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + frameSize)) (S + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    (hwl : ∀ b ∈ wb, b ∈ (view σ H fun _ ↦ False).live ∧ b ∉ onceBuf m)
    (hws : WitSrc wb m.dmem program.decoded.witness (witWe (onceCall V rt S σ H program m))) :
    ∃ hk lq ops, EntrySeg (onceCall V rt S σ H program m) (program.decoded.compiled program.decoded.hints)
      program.decoded.witness wb hk lq ops := by
  obtain ⟨hk, hvk, hf⟩ := h.vecHdr
  have hbk : hk.block lanesBytes = onceBuf m := onceBuf_hdr hvk
  have hbl : bl = programBlocks m.dmem (reg m .rsi) := h.prog.2.2
  have hq : EntryReadsOf (onceCall V rt S σ H program m) wb (hk.block lanesBytes) :=
    { live := fun b hb ↦ by
        rw [hbk]
        rcases List.mem_append.mp hb with hb | hb
        · have hb : b ∈ bl := hbl ▸ hb
          have hl := h.blLive b hb
          have h0 := (h.rt.2.2.1.2.2 b hl).2.2.2.2.1
          exact ⟨mem_view.mpr ⟨hl, h.inputs.1 b hb⟩, fun hx ↦ (h.blOff b hb 0 h0).2 b (List.mem_append_right _ hx) (inRange_offset h0)⟩
        · exact hwl b hb
      got := h.progGot
      image := fun p ⟨r, hr, hp⟩ hx ↦ by
        refine (h.reads p ⟨(reg m .rsi, 216), by simp [onceRd], hx⟩).elim (hC.off r hr p hp) fun ⟨l, hl, hin⟩ ↦ ?_
        obtain ⟨i, hi, rfl⟩ := range_offset hin
        exact h.progGot l hl i hi hx
      lanes := fun b hb p hp hx ↦ by
        obtain ⟨i, hi, rfl⟩ := range_offset hx
        exact ((h.buf b (hbk ▸ hb)).2.2 i hi).2 (reg m .rsi, 216) (by simp [onceRd]) hp }
  obtain ⟨ctrl, N, ops, -, hS⟩ := entrySeg_seed hP (entry_of_shared h hsp hv hO hP callRepr_name).1
    ⟨fun b hb ↦ hlive b (mem_view.mp hb).1, fun b hb ↦ hvec b (mem_view.mp hb).1⟩ (entryRo_of h hC)
    (loopRo_of_shared h hCl) (segImage_of h hC) hq h.prog hws (witOf_slice rfl h.slice)
    (fun b hb ↦ mem_view.mpr ⟨(h.buf b (hbk ▸ hb)).1, (h.buf b (hbk ▸ hb)).2.1⟩) hf hvk
  exact ⟨hk, _, ops, hS⟩

/-- **The image at the entry with the dispatch's `TOPOLOGY`** `w`. -/
theorem imageHere_topo {I : Image} {N : Nat} {w : DataMem} (hI : ImageHere I N σ tb off m) (ht : (topologyLabel, 24) ∈ I.statics)
    (hout : SameOutside m.dmem w InTopo) (hm : ∀ q, InTopo q → (w.get? q).isSome) : ImageHere I N σ tb off { m with dmem := w } := by
  have ho : Obj.In I (.static (topologyLabel, 24)) := ht
  have fix : ∀ g ∈ I.fixed, ∀ q, InRange g.1 g.2 q → w.get? q = m.dmem.get? q := fun g hg q hq ↦
    hout q fun hx ↦ obj_fixed hI.link ho hg hq hx
  refine ⟨hI.sub, hI.link, hI.file.of_same fix, hI.loader.of_same fix, fun g hg ↦ ⟨fun i hi ↦ ?_, (hI.image g hg).2⟩,
    hI.hole.of_sameOutside hout fun q hq ↦ BarFix.mapped (hI.image _ (Obj.region (tb := tb) ho)).1 hq, hI.stk⟩
  by_cases hx : InTopo (g.1 + BitVec.ofNat 64 i)
  · exact hm _ hx
  · show (w.get? _).isSome
    rw [hout _ hx]
    exact (hI.image g hg).1 i hi

/-- **What the function may write** is heap memory of the run, or memory that the run may write. -/
theorem entryWr_heap [CallShape] (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x
    program bl seg m) {q : BitVec 64} (hq : EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m) q) : HeapByte Z σ0 m0 q := by
  have src : SrcByte σ m q → HeapByte Z σ0 m0 q := fun hx ↦ (h.run.1.src hx).imp_right (·.imp_right .inl)
  rcases hq with hq | hq | hq | ⟨b, hb, hq⟩
  · exact h.held q hq
  · exact src (.inl hq)
  · exact src (.inr (.inl hq))
  · exact src (.inr (.inr ⟨b, h.histPre.freed hb (Nat.zero_lt_of_lt hq), hq⟩))

/-- **`seed_run`, where `TOPOLOGY`'s stops are asked only if it is not set at the call** (`StartStopsAt` for the call's own memory). -/
theorem seed_run_at [CallShape] {wb : List Region} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x
      program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    (hwl : ∀ b ∈ wb, b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live ∧ b ∉ onceBuf m)
    (hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) →
      WitSrc wb w program.decoded.witness (witWe (onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })))
    (hmf : program.decoded.mainFrame < maxCells) (hnm : (program.decoded.witness.map (·.1)).Nodup)
    (hset : PlanJob.StartStopsAt ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms m.dmem) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off
      St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q) (hI : ImageHere proveImage n σ tb off m)
    (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame))
    (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame))
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ InRegions proveImage.fixed q) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (w : DataMem) (T : Nat) (r : RtState) (t : Option Hints.GPowHdr)
      (Hq : BitVec 64 → Prop), SameOutside m.dmem w InTopo ∧ TopologyAt T w ∧
        (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq ∧
        programBlocks w (reg m .rsi) = programBlocks m.dmem (reg m .rsi) ∧
        ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg
          { m with dmem := w } ∧
        EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) ∧
        EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) ∧
        RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H)
            program { m with dmem := w }) (program.decoded.compiled program.decoded.hints) program.decoded.witness
          wb x.prog x.input.word0 x.input.word1 rt S T
          (HeapByte Z σ0 m0) (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
            TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) seg r Hq t st) ⟨m, Host.addrOf k⟩ := by
  -- a byte of the entry that is in a block, or in a caller's object, is none of `TOPOLOGY`'s
  have htop : ∀ q, InTopo q → HeldMem σ H q := fun q hq ↦
    .inl (hX q (stat_image (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩))).1
  refine (calls_of_entry_at (fun _ _ wb' ↦ wb' = wb) hpl h hsp hv hO hP callRepr_name
    (fun V w hout h2 ↦ ?_) hmf hnm hset hcs hst hD hX hXO hI hfmt hnew htls L hte henv).mono fun st a ↦ a.imp_right
      fun ⟨w, T, hk, _, h2, hT, _, hout, e, hlv, hlb, a⟩ ↦ ?_
  · have keep : ∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q := fun q hq ↦ hout q fun hx ↦ hq (htop q hx)
    have hr9 := obj_area (h.preVocab hX) (o := (reg m .r9, 24)) (by simp [onceWr]) (Nat.succ_pos _)
    have hbuf : onceBuf { m with dmem := w } = onceBuf m := by
      obtain ⟨hk, hvk, -⟩ := h.vecHdr
      refine (onceBuf_hdr (m := { m with dmem := w }) (Hints.VecHdrAt.of_agree hvk fun q hq ↦ ?_)).symm.trans (onceBuf_hdr hvk)
      obtain ⟨j, hj, rfl⟩ := range_exists hq
      exact keep _ fun hx ↦ hr9.2.2.2 j hj (.inr (.inl (.inl hx)))
    obtain ⟨hk, lq, ops, hS⟩ := entrySeg_blocks h2 hsp hv hO hCl hC hP hlive hvec (fun b hb ↦ ⟨(hwl b hb).1, hbuf ▸ (hwl b hb).2⟩) (hws V w keep)
    exact ⟨hk, wb, lq, ops, rfl, hS⟩
  · obtain ⟨r, t, Hq, b1, b2⟩ := calls_real (m2 := { m with dmem := w }) hT (topoRo_of h2 hC fun _ h ↦ h) hC.got (fun q hq ↦ entryWr_heap h hq) hlive (entry_of_shared h2 hsp hv hO hP callRepr_name).1
      (imageHere_topo hD.img.here (by decide +kernel) hout fun q hq ↦ ((ExecVocab.Sh _).off h2.shared.1 q (ExecVocab.topology _ h2.shared.1 q hq)).1)
      (fun q hq ↦ (hD.img.fixed q hq).1) hvi a
    exact ⟨w, T, r, t, Hq, hout, hT, b1, h2.prog.2.2.symm.trans h.prog.2.2, h2, hlv, hlb, e ▸ b2.monoD fun _ _ h3 ↦
      ⟨h3.1, h3.2 (.of_sums (callRepr_bare h2.prog) (hsp.sums hv))⟩⟩

/-- **From the entry of `execute_once` to the interpreter's precondition**, or a stop in `Stp`: with the flag `seg` at
the call of `segments::run`, else at that of `walk::<Mem>`; and the entry that the walk goes on from (`w`), with its shared precondition. Its write set
is any set of heap bytes. `hwl`, `hws`: the witness's columns are in the blocks `wb`, which are live, none of the shared memory's and none the `Vec`'s buffer. -/
theorem seed_run [CallShape] {wb : List Region} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x
      program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    (hwl : ∀ b ∈ wb, b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live ∧ b ∉ onceBuf m)
    (hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) →
      WitSrc wb w program.decoded.witness (witWe (onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })))
    (hmf : program.decoded.mainFrame < maxCells) (hnm : (program.decoded.witness.map (·.1)).Nodup)
    (hset : PlanJob.StartStops ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off
      St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q) (hI : ImageHere proveImage n σ tb off m)
    (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame))
    (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame))
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ InRegions proveImage.fixed q) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (w : DataMem) (T : Nat) (r : RtState) (t : Option Hints.GPowHdr)
      (Hq : BitVec 64 → Prop), SameOutside m.dmem w InTopo ∧ TopologyAt T w ∧
        (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq ∧
        programBlocks w (reg m .rsi) = programBlocks m.dmem (reg m .rsi) ∧
        ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg
          { m with dmem := w } ∧
        EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) ∧
        EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) ∧
        RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H)
            program { m with dmem := w }) (program.decoded.compiled program.decoded.hints) program.decoded.witness
          wb x.prog x.input.word0 x.input.word1 rt S T
          (HeapByte Z σ0 m0) (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
            TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) seg r Hq t st) ⟨m, Host.addrOf k⟩ :=
  seed_run_at hpl h hsp hv hO hCl hC hP hlive hvec hwl hws hmf hnm (hset.atMem _) hcs hst hD hX hXO hI hfmt hnew htls L hte henv hvi

end

#guard_axioms elems_same
#guard_axioms onceBuf_hdr
#guard_axioms ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.vecHdr
#guard_axioms entrySeg_blocks
#guard_axioms imageHere_topo
#guard_axioms entryWr_heap
#guard_axioms seed_run

end ProverX64V3Clmul.Execute.ExecOnce
