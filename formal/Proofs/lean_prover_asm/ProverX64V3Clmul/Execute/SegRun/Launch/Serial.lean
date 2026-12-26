module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Kit
public import ProverX64V3Clmul.Runtime.DispKit.View
public import ProverX64V3Clmul.Execute.SegRun.Launch.Frame
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Hints.DlogUnique
public import ProverAsm.Model.Segments.E1
public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
public import ProverX64V3Clmul.Execute.SegRun.Worker.KitFixups
public import ProverX64V3Clmul.Execute.LoopEnv

/-!
# `segments::run` part (c) (x86-64): the dispatch's facts at `Launch` (2006)

A segments' dispatch has two threads or more (`threads_two_of_launch`): `qualifies` asks for two
segments, and there are at most as many as threads (`segments.rs:236`). So the inline path of
`dispatch`'s `map_collect` (`num_threads() < 2`) is never taken from `Launch`, and part (c) is the
pool's path (`Launch/Pool`), which uses the rest of this module:

- `launch_head`: the kit's head at `Launch`;
- `launch_names`: the streams' names at the workers' entry;
- `frame_of_done`: the frame across a dispatch.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)

@[expose] public section

/-- The worker's label is `ExecuteRunClosure0`'s entry. -/
example : segTramp = ProverX64V3Clmul.Execute.ExecuteRunClosure0.entryLabel := rfl

end

public section

theorem wordAt8_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  exact (ProverAsm.Runtime.wordOf_lt_pow d a 8).trans_eq (by norm_num)

theorem get?_of_word1 {d : DataMem} {a : BitVec 64} (h : WordAt d a 1 0) : d.get? a = some 0 := by
  have hs := h.1 0 (by decide)
  have hz := ProverX64V3Clmul.Runtime.wordOf_zero_byte h.2 (i := 0) (by decide)
  rw [ProverX64V3Clmul.Trace.add_ofNat_zero] at hs hz
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  rw [hx] at hz ⊢
  simp only [Option.getD_some] at hz
  rw [hz]

variable [Host] {c : Ctx}

/-- **A launch has two threads or more**: it has two segments, at most one a thread. -/
theorem threads_two_of_launch {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Launch c s t yp p n es' bl own σ tb st) :
    2 ≤ c.threads := by
  obtain ⟨v, hv, -⟩ := hL.pass
  exact Nat.le_trans (ProverAsm.Model.Segments.prep_segs hv.prep).1
    (ProverAsm.Model.Segments.segmentCount_le_threads n c.threads)

/-- **The dispatch's head at `Launch`**: the kit's `AtHeadK` (frame base `R - 16`), the task count the
frame's word at `72` (`Launch.segs`), `IN_TASK`'s address the frame's word at `64` (`hitW`). -/
theorem launch_head {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Launch c s t yp p n es' bl own σ tb st)
    {dc : DispCtx} (hbase : dc.base = c.R - 16#64) {lines : Nat → BitVec 64 × Nat}
    (hI : HeadInv segK dc σ lines st.data)
    (hitW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat) :
    AtHeadK segK c.k dc σ lines (segmentCount n c.threads) st := by
  have hb := hL.base
  have hR : dc.base + 16#64 = c.R := by rw [hbase]; exact BitVec.sub_add_cancel _ _
  have hnW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 88) 8 (segmentCount n c.threads) := by
    have e : dc.base + BitVec.ofNat 64 88 = c.R + 72#64 := by rw [hbase]; bv_omega
    rw [e]; exact hL.segs
  have hhr : segK.headRegs = [] := rfl
  exact
    { pc := hb.at'.1
      rsp := by rw [hb.at'.2, hR]
      it := by
        show (segK.headEnv dc st.data).load 0 80 8 = dc.X.it
        rw [ProverX64V3Clmul.Trace.eval_load (v := dc.X.it.toNat)
          (by show WordAt st.data.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat; exact hitW)]
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      cnt := by
        show (segK.headEnv dc st.data).load 0 88 8 = BitVec.ofNat 64 (segmentCount n c.threads)
        exact ProverX64V3Clmul.Trace.eval_load
          (by show WordAt st.data.dmem (dc.base + BitVec.ofNat 64 88) 8 _; exact hnW)
      nLt := wordAt8_lt hnW
      inv := hI
      df := hb.df
      regs := fun _ hr ↦ by rw [hhr] at hr; cases hr
      itW := .inr (.inr (.inl hitW))
      zt := .inl rfl }

/-- **The streams' names at the workers' entry** (`WorkerPre.names`), from the cut `Launch`
(`Launch.names`): the call's shared reads among the workers' `Kr`, memory `d'` agreeing with
`Launch`'s on the streams' `Vec`'s header (at the `Run`) and block. The pool's job's `WorkerPre`
takes it. -/
theorem launch_names {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Launch c s t yp p n es' bl own σ tb st)
    {Kr : BitVec 64 → Prop} (hKr : ∀ q, c.K.reads q → Kr q) {d' : DataMem} {hs : VecHdr}
    (hv : VecHdrAt d' c.ra hs yp.2.1.streams.size)
    (hag : ∀ q, InRange c.ra 24 q ∨ InRegions (hs.block 40) q →
      d'.get? q = st.data.dmem.get? q) :
    ∀ i < yp.2.1.streams.size,
      SegWalk.StreamNameIn Kr d' (hs.ptr + BitVec.ofNat 64 (40 * i)) := by
  have hv0 : VecHdrAt st.data.dmem c.ra hs yp.2.1.streams.size :=
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hv fun q hq ↦ (hag q (.inl hq)).symm
  exact fun i hi ↦ (hL.names hs _ hv0 i hi).transfer hKr fun j hj ↦
    hag _ (.inr (LoopEnv.VecHdr.inBlock (size := 40) (Nat.lt_of_lt_of_le hi hv0.2.2.2) (by omega)))

/-- **The frame from `R`, but the dispatch lock's slot (`R + 16`), across a dispatch** to its end
(`AtDoneK.same`): none of the dispatch's writes (`DispW`), the outputs' bytes `Bf` (off the call's
stack), the memory the runtime could change or what a worker writes that starts late. -/
theorem frame_of_done {dc : DispCtx} (hbase : dc.base = c.R - 16#64) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d0 : MachineData} (hI : HeadInv segK dc σ lines d0)
    (hth : HeadThere segK dc σ lines d0) {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ segK.Stk dc q) {d : DataMem}
    (hs : SameOutside d0.dmem d (fun q ↦ DispW segK dc d0 q ∨ Bf q ∨
      RtMem σ dc.X.T lines d0.dmem q ∨ dc.Late σ q))
    {o : Nat} (ho : o < 2448) (h : o < 16 ∨ 24 ≤ o) :
    d.get? (c.R + BitVec.ofNat 64 o) = d0.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  have hf := hI.fr
  have hfsz : segK.fsz = 2464 := rfl
  have hR : dc.base + 16#64 = c.R := by rw [hbase]; exact BitVec.sub_add_cancel _ _
  have e : c.R + BitVec.ofNat 64 o = dc.base + BitVec.ofNat 64 (o + 16) := by
    rw [← hR, add_add_ofNat, Nat.add_comm]
  rw [e]
  have ho' : o + 16 < segK.fsz := by rw [hfsz]; omega
  have hst := hf.frame_stack ho'
  have hos : OffSlots segK dc (o + 16) := by
    intro s hs'
    have es : segK.slots = [(32, 8, .lock)] := rfl
    rw [es, List.mem_singleton] at hs'
    subst hs'
    exact offSlot_of hf ho' (by rw [hfsz]; decide) (show o + 16 < 32 ∨ 32 + 8 ≤ o + 16 by omega)
  refine hs _ fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact notDispW_frame hI (by omega) ho' hos hx
  · exact hBf _ hx hst
  · rcases hx with hx | hx | ⟨i, hi, hin⟩
    · exact hI.stkOwn _ hst hx
    · exact not_isNone_of_isSome (hI.stkMapped _ hst) hx
    · exact hI.stackX _ hst (.inl (.inr (.inr ⟨i, hi, hin⟩)))
  · obtain ⟨hT, h | ⟨i, -, hi, h⟩⟩ := hx
    · exact (hth.thr _ (.inl h)).2.1 hst
    · exact hI.stackX _ hst (.inl (.inl ⟨hT, hT, .inr (.inl (inRange_entry hi h))⟩))

end

#guard_axioms threads_two_of_launch

end ProverX64V3Clmul.Execute.SegRun.Launch
