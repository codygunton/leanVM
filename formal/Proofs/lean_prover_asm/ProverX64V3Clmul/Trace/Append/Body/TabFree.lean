module

public import ProverX64V3Clmul.Trace.Append.Body.TabDrop
public import ProverX64V3Clmul.Trace.Append.Body.PoolFree

/-!
# The dispatch lock and the result mutex free after a table's inline path (x86-64)

`AtXDropped.free` for the `MUL` and `SET` tables' inline path and frees, from the tasks' loop's start `m0`: with two threads or
more, the `Pool`'s bytes at the frees' end (`AtTDroppedAt`) are `m0`'s (`AtTDroppedAt.pool`), so the dispatch lock is free,
`Pool::entry` closed and the result mutex free at the frees' end if they are at `m0` (`AtTDroppedAt.free`). `TLoopEndAt.pool` is
the loop's and the resize's part, which the pooled path takes too. The `Pool`'s bytes
are none of the call's stack or its regions and not `Loose` at the entry (`SharedApart`); what the loop, the resize, the job,
the inline rows, the fix-up and the frees write is.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m m0 : MachineData} {tb : Tbl} {K : BitVec 64 → Prop}
  {fc : FixCuts} {kE kF : Nat} {ln : Nat → BitVec 64 × Nat}

/-- **The `Pool`'s bytes after a table's tasks' loop and resize** (the resize's state `AState` at `dJ`, with two threads or
more) are the loop's start's; mapped there, off `low`, not `Loose` at the entry. -/
theorem TLoopEndAt.pool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState} {dT : DataMem} {σL : RtState}
    {hv : VecHdr} (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64}
    {i n : Nat} {dJ : DataMem} (a : AState rt S m K (tblCtx C tb σT dT) σ hc cp i n dJ) :
    ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → dJ.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧
      ¬ low C.F S q ∧ ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
  obtain ⟨hl, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -, -⟩ := id hE
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have w0 := (hw hT).1
  intro q hq
  have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inl hq⟩)
  have hsh := E.shared.2.2.2.1 q hpb
  have hmq := E.poolBytes_mapped hT hpb
  have regs : ¬ InRegions C.regs q := fun ⟨b, hb, hin⟩ ↦ hsh.2.2.2 ⟨b, List.mem_append_right _ hb, hin⟩
  have nL : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | h1)
    · exact hsh.2.1 h1
    · exact isSome_not_isNone hmq h1
    · exact hsh.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact regs h1
  have hlo : ¬ low C.F S q := fun hl' ↦ hsh.1 (hP.low_scr hl')
  have hm0 : (m0.dmem.get? q).isSome := w0.since.kept q nL hmq
  have hoL : ¬ σL.own q := fun ho ↦ nL (w0.since.own q ho)
  have eT : dT.get? q = m0.dmem.get? q :=
    hl.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim hoL (isSome_not_isNone hm0)
  have nF : ¬ (tblCtx C tb σT dT).Fresh q := hE.notFresh hlo hoL hm0 fun ⟨b, hb, hin⟩ ↦ regs ⟨b,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))), hin⟩
  refine ⟨(a.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim (fun hh ↦ ?_) nF).trans eT, hm0, hlo, nL⟩
  have hw' : InRange (C.sf + BitVec.ofNat 64 tb.H) 24 q := hh
  exact regs ⟨_, List.mem_cons_self, Tbl.hdr_rows hP.sfNw tb (inRange_le hw' (by omega))⟩

/-- **The `Pool`'s bytes after a table's inline path and frees are the tasks' loop's start's.** -/
theorem AtTDroppedAt.pool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {st : MachineState}
    (hs : AtTDroppedAt fc kE kF tb K rt S C m m0 ln st) :
    ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → st.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, d0, stE, σ1, d1, σF, hE, r, hk, hm, hx, hdst, htask, -⟩ := hs
  obtain ⟨⟨-, -, -, -, hk2, hs2, -⟩, -⟩ := hx
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have a := r.a
  have hcon := (tabCtxK rfl (by cases tb <;> decide) (by cases tb <;> decide) hP r.job).hc
  obtain ⟨lfr, lch, lbf, lds, ltk⟩ := r.loose h hT hE
  intro q hq
  obtain ⟨eJ, hm0, hlo, nL⟩ := hE.pool h hT a q hq
  have regs : ¬ InRegions C.regs q := fun h' ↦ nL (.inr h')
  have hit : ¬ InRange C.it 1 q := fun hi ↦ regs ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hi⟩
  have hH : ¬ C.Hdr tb q := fun hh ↦ regs ⟨_, List.mem_cons_self, Tbl.hdr_rows hP.sfNw tb hh⟩
  -- The job's head.
  have nF : ¬ (tblCtx C tb σT dT).Fresh q := fun h' ↦ nL (lfr q h')
  have eM : md.dmem.get? q = dJ.get? q :=
    r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (sJobW_low hF h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit
  have hmM : (md.dmem.get? q).isSome := by rw [eM, eJ]; exact hm0
  -- The inline rows and the fix-up.
  have offR : OffRows tb.kind (tLayout tb C hv dp cp) q := fun i _ hi0 hr0 ↦ by
    have hi : i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) := hi0
    have hr : rowReg tb.kind cp i q := hr0
    have hposn := (C.Q tb).tpos_idx0 (C.start tb) _ (Nat.le_refl _)
    have hcN : i / 16384 < chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) := by
      rw [hposn] at hi
      unfold chunksOf
      omega
    have ecb : tb.cb = tb.kind.size * 16384 := Nat.mul_comm _ _
    have hlv : (cp (i / 16384), tb.kind.size * 16384) ∈ σ.live := ecb ▸ a.chunks _ hcN
    have hw' := (r.job.la.2.2 _ hlv).2.1
    exact nL (lch _ hcN q (ecb ▸ inBlock_inRange (row_inBlock tb.kind cp i hw') hw' hr))
  have e0 : d0.get? q = md.dmem.get? q := by
    rw [hm q fun hsc ↦ hlo (slot_range_low hF (by omega) (xSpillM_scratch.mp hsc))]
    exact doneTo_out hcon offR 0 _ 0 md.dmem
  have hcap : chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) ≤ hc.cap.toNat := a.capC
  have eE : stE.data.dmem.get? q = d0.get? q := hs2 q fun h' ↦ by
    rcases h' with h' | h' | ⟨c, -, hcN, h'⟩
    · exact hit h'
    · exact hH (show InRange (C.sf + BitVec.ofNat 64 tb.H) 32 q from inRange_of_add h' (by omega) (by omega))
    · have h63 : 24 * hc.cap.toNat < 2 ^ 63 := a.cap63
      refine nL (lbf q ?_)
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < 8 ∧ q = centry hc.ptr c + 16#64 + BitVec.ofNat 64 j :=
        ⟨_, h', (addr_of_sub' _ q).symm⟩
      unfold centry
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
      exact inRange_off0 (by omega) (by omega)
  have hmE : (stE.data.dmem.get? q).isSome := by rw [eE, e0]; exact hmM
  -- The frees.
  have ho : ¬ σ.own q := fun h' ↦ nF (a.ownR q h')
  have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs' ↦ hlo (inRange_le hs' (by omega))
  obtain ⟨e1, m1, o1⟩ : d1.get? q = stE.data.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
    rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
    · exact ⟨rfl, hmE, ho⟩
    · exact x1.keepAt hmE ho stk fun hd ↦ nL (lds q hd)
  have e2 : st.data.dmem.get? q = d1.get? q := by
    rcases htask with ⟨-, -, hd⟩ | ⟨-, x2⟩
    · rw [hd]
    · exact (x2.keepAt m1 o1 stk fun ht ↦ nL (ltk q ht)).1
  rw [e2, e1, eE, e0, eM, eJ]

/-- **The dispatch lock free, `Pool::entry` closed and the result mutex free after a table's inline path and frees**, from the
same at the tasks' loop's start. -/
theorem AtTDroppedAt.free (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {st : MachineState}
    (hs : AtTDroppedAt fc kE kF tb K rt S C m m0 ln st)
    (hlf : LockFree C m0.dmem) (hcl : EntryClosed C m0.dmem) (hrf : ResultFree C m0.dmem) :
    LockFree C st.data.dmem ∧ EntryClosed C st.data.dmem ∧ ResultFree C st.data.dmem :=
  have keep := hs.pool h hT
  ⟨hlf.of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    hcl.of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    hrf.of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show 544 + 16 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TLoopEndAt.pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtTDroppedAt.pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtTDroppedAt.free
