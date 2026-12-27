module

public import ProverX64V3Clmul.Trace.Append.Body.DrowOpenJob
public import ProverX64V3Clmul.Trace.Drow
public import ProverX64V3Clmul.Trace.Append.Body.XRelJoin

/-!
# A `.drow` table's dispatch under the pool's contract, from its opening (x86-64)

From `AtDOpen.openJob`'s one opening and job: its rows apart from each other and from the dispatcher's `WORKER_ID`
(`drow_rowsApart`: distinct chunks apart by the resize's `sep`; a row's byte `DSrc`, so `Loose` at the entry, so no byte of
the dispatch's); the trampoline's reads off the rows and the cell (`drow_readsOff`); the claims `Confined` to their rows and
the reads (`drow_confinedR`) and apart (`drow_hap`). `AtDOpen.dispatch` applies the generic trampoline (`Drow.trampoline_in`
for `tLayout D.t`) and `ClaimRunIn.dispatch` once.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **The dispatcher's `WORKER_ID` is no `DSrc` byte**: such a byte is `Loose` at the entry, so none of the dispatch's reads. -/
theorem dsrc_cell (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {q : BitVec 64} (hc : InRange C.cell 8 q) (hq : DSrc D.t C m0 σL q) : False :=
  (loose_off (D := D) h hT (dsrc_loose hT hE hq)).1 (.inl (.inr (.inr (.inr (.inl hc)))))

/-- **The job's rows are apart** (`RowsApart`): from each other (one chunk's rows by their offsets, distinct chunks by the
resize's `sep`) and from the dispatcher's `WORKER_ID` (`dsrc_cell`). -/
theorem drow_rowsApart (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) σ hc cp (chunksOf (tblCtx C D.t σT d0).E)
      (chunksOf (tblCtx C D.t σT d0).E) dJ)
    {md : MachineData} (J : JobSt S C m D.t hv dp cp σ md) :
    RowsApart .drow cp ((C.Q D.t).tpos (C.start D.t) ((C.Q D.t).idx (C.Q D.t).P 0)) C.cell := by
  have hla : LiveApart σ md.dmem := J.la
  have hposn := (C.Q D.t).tpos_idx0 (C.start D.t) _ (Nat.le_refl _)
  have hcN : ∀ {i}, i < (C.Q D.t).tpos (C.start D.t) ((C.Q D.t).idx (C.Q D.t).P 0) →
      i / 16384 < chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) := fun {i} hi ↦ by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have hcb : D.t.cb = RowKind.drow.size * 16384 := Tbl.cb_drow hX.tab.kind
  have hlive : ∀ {i}, i < (C.Q D.t).tpos (C.start D.t) ((C.Q D.t).idx (C.Q D.t).P 0) →
      (cp (i / 16384), D.t.cb) ∈ σ.live := fun hi ↦ J.chunks _ (hcN hi)
  -- A row's byte, as a number: in its chunk, at its offset.
  have rowNat : ∀ {i} {q : BitVec 64}, i < (C.Q D.t).tpos (C.start D.t) ((C.Q D.t).idx (C.Q D.t).P 0) →
      rowReg .drow cp i q → (cp (i / 16384)).toNat + 24 * (i % 16384) ≤ q.toNat ∧
        q.toNat < (cp (i / 16384)).toNat + 24 * (i % 16384) + 24 ∧ InRange (cp (i / 16384)) D.t.cb q := by
    intro i q hi hq
    have hw := (hla.2.2 _ (hlive hi)).2.1
    have hin : InRange (cp (i / 16384)) D.t.cb q := by
      rw [hcb] at hw ⊢
      exact inBlock_inRange (row_inBlock .drow cp i hw) hw hq
    have hw' : (cp (i / 16384)).toNat + 393216 ≤ 2 ^ 64 := by rw [hcb] at hw; exact hw
    have hlt : i % 16384 < 16384 := Nat.mod_lt _ (by decide)
    have e : (rowAddr .drow cp i).toNat = (cp (i / 16384)).toNat + 24 * (i % 16384) := by
      simp only [rowAddr, RowKind.size, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hq' : InRange (rowAddr .drow cp i) 24 q := hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq'
    exact ⟨hq'.1, hq'.2, hin⟩
  refine ⟨fun i i' hi hi' hne q hq hq' ↦ ?_, fun i hi j hj hq ↦ ?_⟩
  · obtain ⟨a1, a2, a3⟩ := rowNat hi hq
    obtain ⟨b1, b2, b3⟩ := rowNat hi' hq'
    by_cases hcc : i / 16384 = i' / 16384
    · rw [← hcc] at b1 b2
      have : i % 16384 = i' % 16384 := by omega
      exact hne (by rw [← Nat.div_add_mod i 16384, ← Nat.div_add_mod i' 16384, hcc, this])
    · exact (hA.sep _ (hcN hi) q a3).2 _ (hcN hi') (Ne.symm hcc) b3
  · exact dsrc_cell h hT hE (inRange_off0 hj (by decide)) (drow_rowWhere hX hE hA J hi hq).2

/-- **The trampoline's reads are off the rows and the dispatcher's `WORKER_ID`**: a frame word (no cell, a fixed byte, is
`low`) or an `DSrc` byte (`dsrc_cell`). -/
theorem drow_readsOff (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hD : DstOk (tblCtx C D.t σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m D.t hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout D.t C hv dp cp).Reads .drow q) :
    (∀ i, (tLayout D.t C hv dp cp).pos 0 ≤ i → i < (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).n →
      ¬ rowReg .drow cp i q) ∧ ¬ InRange C.cell 8 q := by
  have hP := h.toAppendCallPre
  refine ⟨fun i h0 hi ↦ (tabCtx hX.tab.kind hP J).inv.apart q hq i h0 hi, fun hc ↦ ?_⟩
  rcases drow_readsWhere hX hP hE hD J hq with hf | ⟨-, hm⟩
  · exact (hP.fixed q (.inl (.inr (.inr (.inr (.inl hc)))))).2.2.2.1 (frame_scr' hP hf)
  · exact dsrc_cell h hT hE hc hm

/-- **The job's claims are confined** to their tasks' rows and the trampoline's reads, none of them the dispatcher's
`WORKER_ID` (`XHead.confinedR` for the table). -/
theorem drow_confinedR (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) σ hc cp (chunksOf (tblCtx C D.t σT d0).E)
      (chunksOf (tblCtx C D.t σT d0).E) dJ)
    (hD : DstOk (tblCtx C D.t σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m D.t hv dp cp σ md) :
    Confined (appendEff .drow cp (C.bytes D.t) (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len
        (tLayout D.t C hv dp cp).n)
      (appendW .drow cp (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n)
      (fun _ ↦ (tLayout D.t C hv dp cp).Reads .drow) C.cell := by
  obtain ⟨c1, c2, c3⟩ := regions_confined
    (((rows_taskRegions (drow_rowsApart hX h hT hE hA J) (C.bytes D.t)).ranges
      (tabCtx hX.tab.kind h.toAppendCallPre J).hc.disjoint) (tLayout D.t C hv dp cp).n)
  exact ⟨c1, fun c d d' hdd p hw ↦ c2 c d d' (fun p hp ↦ hdd p (hp.elim False.elim .inr)) p hw,
    fun c i hi ↦ ⟨(c3 c i hi).1, fun hR ↦ (drow_readsOff hX h hT hE hD J hR).2 (inRange_off0 hi (by decide))⟩⟩

/-- **`hap` for the job**: claims on ranges apart do not race (`XHead.hap` for the table). -/
theorem drow_hap (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) σ hc cp (chunksOf (tblCtx C D.t σT d0).E)
      (chunksOf (tblCtx C D.t σT d0).E) dJ)
    (hD : DstOk (tblCtx C D.t σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m D.t hv dp cp σ md) :
    ∀ c c', ClaimOf C.T (tLayout D.t C hv dp cp).n c → ClaimOf C.T (tLayout D.t C hv dp cp).n c' → RangesApart c c' →
      ∀ q, appendW .drow cp (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n c q →
        ¬ appendW .drow cp (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n c' q ∧
          ¬ (tLayout D.t C hv dp cp).Reads .drow q := by
  have X := tabCtx hX.tab.kind h.toAppendCallPre J
  intro c c' _ _ hra q hw
  have ht := (rows_taskRegions (drow_rowsApart hX h hT hE hA J) (C.bytes D.t)).ranges X.hc.disjoint (tLayout D.t C hv dp cp).n
  obtain ⟨t, h1, h2, htn, hr⟩ := hw
  refine ⟨fun ⟨t', h1', h2', htn', hr'⟩ ↦ ht.disjoint t t' htn htn' (fun e ↦ ?_) q hr hr', fun hR ↦ ?_⟩
  · subst e
    unfold RangesApart at hra
    omega
  · obtain ⟨e, he1, -, hen, hrr⟩ := hr
    exact (drow_readsOff hX h hT hE hD J hR).1 e ((X.hc.pos_zero_le t).trans he1) hen hrr

end

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A table's dispatch from its opening `o`**, under the pool's contract (`xor_dispatch` for the table), with
the result mutex free at the opening: with `MPubAt`'s own job witnesses (`JRaw` at `POOL`'s test `st`), the site is at the wait's
end in a state of the wait's invariant, the wait over, memory as `DrainEnd` says of the view `P.view K0 C Sd o` (but for what the
pool's threads may write), the workers' entries as `Woken` says, all from the one dispatch; and there the release's start
(`DOut`) with the bytes it tests (`XVals`, `xpost_vals` from the view's). -/
theorem AtDOpen.dispatch (hX : P.Ok) {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtDOpen P K0 rt S C m o) (hrf : ResultFree C o.data.dmem) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l ∧ DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st ∧
      JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data ∧ Kept st.data.dmem (P.view K0 C Sd o.data).dmem ∧
      (∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
        (P.view K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q) ∧ PoolWay rt C m σ l (P.view K0 C Sd o.data).dmem ∧
      rspOf (P.view K0 C Sd o.data) = C.F - 8#64 ∧ reg (P.view K0 C Sd o.data) .rdi = C.p ∧
      Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (K0 + P.oWait + 18) ∧
        Quiet.Inv (xwaitCtx C.p (P.view K0 C Sd o.data)) (K0 + P.oWait) P.waitTable s ∧
        (∃ j, Waited C.p j s.data.dmem) ∧
        (∃ σ'' lines', DrainEnd Sd C.T (appendJob .drow (slot C.F 96) (Tbl.vt D.t) (tLayout D.t C hv dp cp).n) 0
          (appendEff .drow cp (C.bytes D.t) (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len
            (tLayout D.t C hv dp cp).n)
          (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l (P.view K0 C Sd o.data)
          { P.view K0 C Sd o.data with dmem := s.data.dmem } σ'' lines') ∧
        ProverAsm.Runtime.Woken C.T C.wp σ.thr (P.view K0 C Sd o.data).dmem s.data.dmem ∧
        DOut P K0 C.p C.F s ∧ XVals C.p s.data.dmem) o := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, hr13, hrbp, hguard, hvals, O, J1, J2⟩ :=
    AtDOpen.openJob hX (Sw := Sw) h hcode hbud ho
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hnw' : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  have J := (r.jobSt hX.tab.kind hP hE).1
  have hA := O.dispatchAt h hT
  rw [hX.tab.kind] at hA
  have hcf := drow_confinedR hX h hT hE r.a r.dst J
  have hv0 := hvals hrf
  have hsp : rspOf (P.view K0 C Sd o.data) + 8#64 = C.F := by rw [hrsp, BitVec.sub_add_cancel]
  have eS : (slot C.F 24).toNat = C.F.toNat + 24 := by
    have := hF.hi
    unfold slot
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.F.toNat + 24 < 2 ^ 64 by omega)]
  have eP : (C.p + BitVec.ofNat 64 536).toNat = C.p.toNat + 536 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 536 < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.p.toNat + 536 < 2 ^ 64 by omega)]
  have inPool : ∀ q, InRange (C.p + BitVec.ofNat 64 536) 32 q → InRange C.p ProverAsm.Runtime.poolBytes q := fun q hq ↦ by
    rw [Open.inRange_iff (by rw [eP]; omega), eP] at hq
    rw [Open.inRange_iff (by unfold ProverAsm.Runtime.poolBytes; omega)]
    unfold ProverAsm.Runtime.poolBytes
    omega
  have e : C.p = reg (P.view K0 C Sd o.data) .rdi := O.site.rdi.symm
  refine ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, e.symm, ?_⟩
  refine (ClaimRunIn.dispatch hd hA
    (Drow.trampoline_in hpT rt h56 (tLayout D.t C hv dp cp) (Parts.tpos_consecutive (C.Q D.t) (C.start D.t)) (Tbl.vt D.t)
      C.cell)
    hcf (drow_hap hX h hT hE r.a r.dst J) J1 J2).mono fun s hst ↦ ?_
  rcases hst with hst | ⟨hpc, hI, hWt, hE', hwk⟩
  · exact hst.elim
  obtain ⟨hrsp', hr13', hrbp', hdf', h24⟩ := drow_wait_out hX hcode hI hpc
  have hA' := hA
  have J1' := J1
  have hI' := hI
  have hv0' := hv0
  rw [e] at hA' J1' hI' hv0'
  obtain ⟨hmF, hmP, hmG⟩ := xpost_mapped hA' hcf J1' hI' hE'
  rw [hsp] at hmF
  rw [← e] at hmP
  have hvs := xpost_vals hA' hcf J1' hE'.choose_spec.choose_spec hv0'
  rw [← e] at hvs
  have hout : DOut P K0 C.p C.F s := {
    pc := by rw [hpc, Nat.add_assoc, hX.eRel]
    rsp := by show rspOf s.data = C.F; rw [hrsp', hsp]
    r13 := hr13'.trans hr13
    rbp := hrbp'.trans hrbp
    df := hdf'
    frameM := hmF
    frameNw := by show (slot C.F 24).toNat + 8 ≤ 2 ^ 64; rw [eS]; have := hF.hi; omega
    gpcM := hmG
    gpcNw := h.pub.panicNw
    poolM := hmP
    poolNw := by show (C.p + BitVec.ofNat 64 536).toNat + 32 ≤ 2 ^ 64; rw [eP]; omega
    apF := apart_of_disj (by decide) (by decide) (by rw [eP]; omega) (by rw [eS]; have := hF.hi; omega) fun q hq hs ↦
      poolLow _ (inPool q hq) (slot_range_low hF (by omega) hs)
    apG := apart_of_disj (by decide) (by decide) (by rw [eP]; omega) h.pub.panicNw fun q hq hg ↦
      (h.pool hT).not_statics ⟨hT, .inl (inPool q hq)⟩ (.inr (.inr hg))
    guard := hguard.of_agree fun i hi ↦ h24 _ (by rw [hsp]; exact inRange_ofLt hi) }
  rw [← e] at hWt
  exact ⟨hpc, hI, hWt, hE', hwk, hout, hvs⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dsrc_cell
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_rowsApart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_readsOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_confinedR
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_hap
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.dispatch
