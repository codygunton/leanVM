module

public import ProverX64V3Clmul.Pool.FinishCall.OutDrops

/-!
# What `finish` leaves once the outputs are dropped: the model's rows and `steps` (x86-64)

`outs_end`: from `RowSet::append`'s return (`4669`) through `finish`'s end (`4679`) and the outputs' drops to `L755` (`4690`). The
six tables of the run's `RowSet` hold the rows of the model's `rs.append ps` (`RowSetIn`, in the terms of the trace's readers),
where `rs` are the run's rows at the entry `L567` (`Here.old_rows`: kept to the call) and `ps` the outputs' rows and offsets as
both passes have left them (`PartsRows`); and `steps`' block, which `finish` has grown, holds the old states and each output's
(`SCtx.BE`).

`PartsRows` is a premise of the rows' clause; `PartsRead` proves it for the rows that memory holds after both passes.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Trace (Row Rows RowSet Xrow Srow Drow Jrow Krow)
open ProverAsm.Contract.Layout (XrowAt SrowAt DrowAt JrowAt KrowAt)
open ProverX64V3Clmul.DropGlue.RunVec2 (RunVec2DropSpecH)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Trace.Append (Tbl CallG AppendCallPre AppendCallSite RowMem RowsIn SrcIn PartsModel
  xrow_mem srow_mem drow_mem jrow_mem krow_mem)
open ProverX64V3Clmul.Trace.Append.Body (AppendRetOff TabFin mem_outBlk TabOut.rowsIn)

@[expose] public section

/-- **Table `tb` of the parts `ps`**: the parts' chunks are the model's (`PartsModel`) and hold its rows and offsets in memory `M`
(`SrcIn`). -/
structure TabParts {α γ : Type} [Row α] (C : CallG) (tb : Tbl) (toT : α → γ) (rowAt : DataMem → BitVec 64 → γ → Prop)
    (ps : List (RowSet × Array UInt32)) (rows : RowSet → Rows α) (M : DataMem) : Prop where
  parts : PartsModel (C.Q tb) ps rows
  src : SrcIn tb.kind.size toT rowAt (C.Q tb) ps rows (C.src tb) M

/-- **The outputs' rows as `finish` gives them to `RowSet::append`**: the parts `ps`, one per output, its rows with their fixups and
its offsets, in the memory `M` after both passes. -/
structure PartsRows (C : CallG) (M : DataMem) (ps : List (RowSet × Array UInt32)) : Prop where
  xor : TabParts C .xor Xrow.toTables XrowAt ps (·.xor) M
  mul : TabParts C .mul Xrow.toTables XrowAt ps (·.mul) M
  set : TabParts C .set Srow.toTables SrowAt ps (·.set) M
  deref : TabParts C .deref Drow.toTables DrowAt ps (·.deref) M
  jump : TabParts C .jump Jrow.toTables JrowAt ps (·.jump) M
  keccak : TabParts C .kec Krow.toTables KrowAt ps (·.keccak) M

end

public section

namespace FinG

variable {F : FinG} {rt : Runtime} {σ1 σ2 σ' σ : RtState} {l1 l2 l : Nat → BitVec 64 × Nat}
  {m1 m2 d1 dS d : DataMem} {hh : VecHdr} {pp b : BitVec 64} {m : MachineData} {D : List (BitVec 64 × Nat)}
  {W : BitVec 64 → Prop} {sb : BitVec 64 → Prop} {rs0 : BitVec 64} {obl : Nat → List (BitVec 64 × Nat)}

section
variable [Kraken.Labels]

/-- One finished table, as the model's rows. -/
theorem tab_rows {α γ : Type} [Row α] [Inhabited α] {S Sw Sd : Nat} {C : CallG} {M : DataMem}
    (hS : AppendCallPre rt S Sw Sd C m) (la : LiveApart σ d) {tb : Tbl} {hc : VecHdr} {cp : Nat → BitVec 64}
    (f : TabFin tb 6 C m σ d hc cp)
    (hb : C.bytes tb = (C.Q tb).byRow (C.start tb) (Trace.Append.rowVal tb.kind (C.Q tb) (C.src tb) M))
    {toT : α → γ} {rowAt : DataMem → BitVec 64 → γ → Prop} (hk : RowMem tb.kind toT rowAt) {l : List α}
    (hold : RowsIn tb.kind.size rowAt m.dmem (C.sf + BitVec.ofNat 64 tb.H) (l.map toT).toArray)
    {ps : List (RowSet × Array UInt32)} {rows : RowSet → Rows α} (hP : TabParts C tb toT rowAt ps rows M) :
    RowsIn tb.kind.size rowAt d (C.sf + BitVec.ofNat 64 tb.H) ((l ++ Rows.appended ps rows).map toT).toArray := by
  have hnw : NoWrap hc.ptr (24 * hc.cap.toNat) := by
    by_cases h0 : hc.cap = 0
    · rw [h0]
      unfold NoWrap
      have := hc.ptr.isLt
      simp
      omega
    · exact (la.2.2 _ (f.live (hc.ptr, 24 * hc.cap.toNat) (mem_outBlk.mpr (.inl (by
        simp only [VecHdr.block, h0, ↓reduceIte, List.mem_singleton]))))).2.1
  have hl : l.length = C.start tb := by
    have h1 := hold.1
    have h2 := hS.len tb
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat] at h1
    have := Trace.Append.wordAt_eq h1 h2
    simpa using this
  exact TabOut.rowsIn hk f.out hnw hl hold (hS.vec tb) (hS.clen tb) (hS.ptrs tb) hP.parts hP.src hb

omit [Kraken.Labels] in
/-- The rows' bytes at the call are the sources', read after both passes. -/
theorem callG_bytes (tb : Tbl) : (F.callG m2 l2 σ' pp).bytes tb =
    ((F.callG m2 l2 σ' pp).Q tb).byRow ((F.callG m2 l2 σ' pp).start tb)
      (Trace.Append.rowVal tb.kind ((F.callG m2 l2 σ' pp).Q tb) ((F.callG m2 l2 σ' pp).src tb) m2) := rfl

/-- **The six tables after `RowSet::append` hold the model's `rs.append ps`.** -/
theorem LeftOff.rows {S Sw Sd : Nat} (hS : AppendCallPre rt S Sw Sd (F.callG m2 l2 σ' pp) m)
    (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) {rs : RowSet} {ps : List (RowSet × Array UInt32)}
    (hwf : rs.WF) (hold : RowSetIn m.dmem F.rows rs.toTables) (hM : PartsRows (F.callG m2 l2 σ' pp) m2 ps) :
    RowSetIn d F.rows (rs.append ps).toTables := by
  obtain ⟨hc, cp, f, -⟩ := w.fin
  have f := fun t ↦ (f t).toTabFin
  have la : LiveApart σ d := w.rt.2.1
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ProverAsm.Model.Trace.RowSet.toList_append hwf ps
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold ProverAsm.Model.Trace.RowSet.toTables <;> dsimp only
  · rw [e1]; exact tab_rows (C := F.callG m2 l2 σ' pp) hS la (f .xor) (callG_bytes .xor) xrow_mem hold.xor hM.xor
  · rw [e2]; exact tab_rows (C := F.callG m2 l2 σ' pp) hS la (f .mul) (callG_bytes .mul) xrow_mem hold.mul hM.mul
  · rw [e3]; exact tab_rows (C := F.callG m2 l2 σ' pp) hS la (f .set) (callG_bytes .set) srow_mem hold.set hM.set
  · rw [e4]; exact tab_rows (C := F.callG m2 l2 σ' pp) hS la (f .deref) (callG_bytes .deref) drow_mem hold.deref hM.deref
  · rw [e5]; exact tab_rows (C := F.callG m2 l2 σ' pp) hS la (f .jump) (callG_bytes .jump) jrow_mem hold.jump hM.jump
  · rw [e6]; exact tab_rows (C := F.callG m2 l2 σ' pp) hS la (f .kec) (callG_bytes .kec) krow_mem hold.keccak hM.keccak

/-- **`steps`' block is none that `finish` frees.** -/
theorem Here.steps_freed (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) {b0 : BitVec 64 × Nat} (hb : b0 ∈ hh.block 200) : b0 ∉ F.freed pp b := by
  have hq := inRange_first (H.cm.sm.rt.2.1.2.2 b0 (H.cm.sm.blk b0 hb).1).2.2.2.2.1
  have hborn := H.cm.sm.born b0.1 ⟨b0, hb, hq⟩
  unfold freed
  by_cases hL : F.L = 0
  · simp [hL]
  · rw [ite_eq_right hL]
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · -- The buffer is live at `L731`, of the runtime's bytes at `L567`; `steps`' block is made since.
      obtain ⟨h1, h2, -⟩ := hC.bufLive hL
      have hA := H.after.rt.2.1
      rcases hborn with h | h | ⟨s, hs, h⟩
      · exact Trace.Append.not_own_of_live hA h1 hq h
      · have := H.k1 _ (live_mapped hA h1 hq)
        have h' : (d1.get? b).isNone := h
        rw [Option.isNone_iff_eq_none.mp h'] at this
        exact absurd this (by simp)
      · refine H.pre.steps_notRt ⟨s, hs, h⟩ (hF.reach.rtMem ?_)
        have := h2 0 (by omega)
        rwa [BitVec.add_zero] at this
    · rw [List.mem_singleton] at hm
      subst hm
      have := (H.cm.parts hL).notSteps 0 (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hL))
      rw [BitVec.add_zero] at this
      exact this ⟨_, hb, hq⟩

/-- **`steps`' block after the append**: live, with the states that `finish` has appended. -/
theorem LeftOff.steps (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d)
    (hD : ∀ b0 ∈ hh.block 200, b0 ∉ D) :
    (∀ b0 ∈ hh.block 200, b0 ∈ σ.live) ∧ BytesAt d hh.ptr ((F.C σ2 m2).at d1).BE := by
  refine ⟨fun b0 hb ↦ (w.foreign b0 (H.steps_foreign hb) (hD b0 hb)).1, fun i hi ↦ ?_⟩
  have hle := H.cm.sm.blen
  have h63 := H.cm.sm.cap63
  have hcap : hh.cap ≠ 0 := fun h0 ↦ by
    have : hh.cap.toNat = 0 := by rw [h0]; rfl
    omega
  have hb : (hh.ptr, 200 * hh.cap.toNat) ∈ hh.block 200 := by
    simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
  have hq : InRange hh.ptr (200 * hh.cap.toNat) (hh.ptr + BitVec.ofNat 64 i) := inRange_add (by omega) (by omega)
  rw [(w.foreign _ (H.steps_foreign hb) (hD _ hb)).2 _ hq,
    H.cm.same _ fun hr ↦ H.cm.live _ (H.ret_stk hr) ⟨_, (H.cm.sm.blk _ hb).1, hq⟩]
  exact H.cm.sm.bytes i hi

end

/-- `steps`' block is none that a drop frees. -/
theorem Here.steps_dropped [Kraken.Labels] (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) (o : F.OutsHeap obl) (e : F.FinEntry) {b0 : BitVec 64 × Nat} (hb : b0 ∈ hh.block 200) :
    ∀ {j}, j ≤ F.L → b0 ∉ F.dropped obl pp b j
  | 0, _ => H.steps_freed hF hC hb
  | j + 1, hj => fun h ↦ by
    rcases List.mem_append.mp h with h | h
    · -- An output's block is live at `L567`; `steps`' is the old one or made since.
      have hB := List.mem_append_right F.A.sfBlks (o.obl_mem hj h)
      have hl := H.pre.blks.live _ hB
      have hq := inRange_first (H.pre.live.2.2 b0 hl).2.2.2.2.1
      exact H.not_born (e.blk_firm H.pre hB hq).old (H.cm.sm.born b0.1 ⟨b0, hb, hq⟩)
    · exact H.steps_dropped hF hC o e hb (Nat.le_of_lt hj) h

/-- **From `RowSet::append`'s return to `L755`** (`4669` to `4690`): `finish` ended and the outputs dropped; the six tables hold the
rows of the model's `rs.append ps`, for the run's rows `rs` at `L567` and any parts `ps` whose rows the outputs hold after both
passes (`PartsRows`); and `steps` the states. -/
theorem outs_end [Host] {k : Nat} (hp : Placed code k) (hfree : FreeSpec rt F.Sap) (hd : RunVec2DropSpecH rt F.Sap)
    (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) (cl : F.CalledAl k rt σ2 l2 m2 σ' pp m) {S Sw Sd : Nat}
    (hS : AppendCallSite rt S Sw Sd (F.callG m2 l2 σ' pp) m) (o : F.OutsHeap obl) (e : F.FinEntry) (hx : F.FixPre sb)
    (hc : F.CntPre rs0) {st : MachineState}
    (r : AppendRetOff rt F.Sap (F.callG m2 l2 σ' pp) m σ l st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtR k 4690 F.R st' ∧ ∃ σE,
      F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σE l st'.data.dmem ∧
      (∀ (rs : RowSet) (ps : List (RowSet × Array UInt32)), rs.WF → RowSetIn F.d F.rows rs.toTables →
        PartsRows (F.callG m2 l2 σ' pp) m2 ps → RowSetIn st'.data.dmem F.rows (rs.append ps).toTables) ∧
      ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here rt σ2 l2 m2 d1 dS σ' hh pp m ∧ (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧
        BytesAt st'.data.dmem hh.ptr ((F.C σ2 m2).at d1).BE ∧ (F.C σ2 m2).StepsAl hh) st := by
  obtain ⟨d1, dS, hh, H, hal⟩ := cl.here
  refine (finish_frees hp hfree hF hC cl.toCalled r).bind fun st1 ⟨ha, σE, w⟩ ↦
    (outs_drop hp hd hF hC hS H o e hx hc ha w).mono fun st2 ⟨ha2, σ3, w2⟩ ↦ ?_
  have hs := w2.steps H fun _ hb ↦ H.steps_dropped hF hC o e hb le_rfl
  exact ⟨ha2, σ3, w2, fun rs ps hwf hold hM ↦ w2.rows hS.toAppendCallPre hwf (H.old_rows e hx hc hold) hM, d1, dS, hh, H, hs.1, hs.2, hal⟩

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.rows
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.steps_freed
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.steps
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.outs_end
