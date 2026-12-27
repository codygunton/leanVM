module

public import ProverX64V3Clmul.Trace.Append.Body.MulOpenJob
public import ProverX64V3Clmul.Trace.Drow
public import ProverX64V3Clmul.Trace.Append.Body.XRelJoin

/-!
# The `MUL` table's dispatch under the pool's contract, from its opening (x86-64)

`xor_dispatch` for the `MUL` table. From `AtMOpen.openJob`'s one opening and job (`MPubAt`'s own job witnesses, `MRaw` at
`POOL`'s test; `JobSt` by `MRaw.jobSt`); its rows apart from each other and from the dispatcher's `WORKER_ID`
(`mul_rowsApart`: distinct chunks apart by the resize's `sep`; a row's byte `MSrc`, so `Loose` at the entry, so no byte of the
dispatch's); the trampoline's reads off the rows and the cell (`mul_readsOff`); the claims `Confined` to their rows and the reads
(`mul_confinedR`) and apart (`mul_hap`). `AtMOpen.dispatch` applies the generic trampoline (`Drow.trampoline_in` for
`tLayout .mul`) and `ClaimRunIn.dispatch` once, on `AtMOpen.openJob`'s `Opening`, `JobOk` and invariant.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **The dispatcher's `WORKER_ID` is no `MSrc` byte**: such a byte is `Loose` at the entry, so none of the dispatch's reads. -/
theorem msrc_cell (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    {q : BitVec 64} (hc : InRange C.cell 8 q) (hq : MSrc C m0 σL q) : False :=
  (loose_off h hT (msrc_loose hT hE hq)).1 (.inl (.inr (.inr (.inr (.inl hc)))))

/-- **The `MUL` job's rows are apart** (`RowsApart`): from each other (one chunk's rows by their offsets, distinct chunks by the
resize's `sep`) and from the dispatcher's `WORKER_ID` (`msrc_cell`). -/
theorem mul_rowsApart (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    {md : MachineData} (J : JobSt S C m .mul hv dp cp σ md) :
    RowsApart .drow cp ((C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0)) C.cell := by
  have hla : LiveApart σ md.dmem := J.la
  have hposn := (C.Q .mul).tpos_idx0 (C.start .mul) _ (Nat.le_refl _)
  have hcN : ∀ {i}, i < (C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0) →
      i / 16384 < chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) := fun {i} hi ↦ by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have hlive : ∀ {i}, i < (C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0) →
      (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ.live := fun hi ↦ J.chunks _ (hcN hi)
  -- A row's byte, as a number: in its chunk, at its offset.
  have rowNat : ∀ {i} {q : BitVec 64}, i < (C.Q .mul).tpos (C.start .mul) ((C.Q .mul).idx (C.Q .mul).P 0) →
      rowReg .drow cp i q → (cp (i / 16384)).toNat + 24 * (i % 16384) ≤ q.toNat ∧
        q.toNat < (cp (i / 16384)).toNat + 24 * (i % 16384) + 24 ∧ InRange (cp (i / 16384)) Tbl.mul.cb q := by
    intro i q hi hq
    have hw := (hla.2.2 _ (hlive hi)).2.1
    have hin := inBlock_inRange (row_inBlock .drow cp i hw) hw hq
    have hw' : (cp (i / 16384)).toNat + 393216 ≤ 2 ^ 64 := hw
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
  · exact msrc_cell h hT hE (inRange_off0 hj (by decide)) (mul_rowWhere hE hA J hi hq).2

/-- **The `MUL` trampoline's reads are off the rows and the dispatcher's `WORKER_ID`**: a frame word (no cell, a fixed byte, is
`low`) or an `MSrc` byte (`msrc_cell`). -/
theorem mul_readsOff (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hD : DstOk (mulCtx C σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .mul hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout .mul C hv dp cp).Reads .drow q) :
    (∀ i, (tLayout .mul C hv dp cp).pos 0 ≤ i → i < (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).n →
      ¬ rowReg .drow cp i q) ∧ ¬ InRange C.cell 8 q := by
  have hP := h.toAppendCallPre
  refine ⟨fun i h0 hi ↦ (tabCtx rfl hP J).inv.apart q hq i h0 hi, fun hc ↦ ?_⟩
  rcases mul_readsWhere hP hE hD J hq with hf | ⟨-, hm⟩
  · exact (hP.fixed q (.inl (.inr (.inr (.inr (.inl hc)))))).2.2.2.1 (frame_scr' hP hf)
  · exact msrc_cell h hT hE hc hm

/-- **The `MUL` job's claims are confined** to their tasks' rows and the trampoline's reads, none of them the dispatcher's
`WORKER_ID` (`XHead.confinedR` for the `MUL` table). -/
theorem mul_confinedR (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    (hD : DstOk (mulCtx C σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .mul hv dp cp σ md) :
    Confined (appendEff .drow cp (C.bytes .mul) (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len
        (tLayout .mul C hv dp cp).n)
      (appendW .drow cp (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n)
      (fun _ ↦ (tLayout .mul C hv dp cp).Reads .drow) C.cell := by
  obtain ⟨c1, c2, c3⟩ := regions_confined
    (((rows_taskRegions (mul_rowsApart h hT hE hA J) (C.bytes .mul)).ranges
      (tabCtx rfl h.toAppendCallPre J).hc.disjoint) (tLayout .mul C hv dp cp).n)
  exact ⟨c1, fun c d d' hdd p hw ↦ c2 c d d' (fun p hp ↦ hdd p (hp.elim False.elim .inr)) p hw,
    fun c i hi ↦ ⟨(c3 c i hi).1, fun hR ↦ (mul_readsOff h hT hE hD J hR).2 (inRange_off0 hi (by decide))⟩⟩

/-- **`hap` for the `MUL` job**: claims on ranges apart do not race (`XHead.hap` for the `MUL` table). -/
theorem mul_hap (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    (hD : DstOk (mulCtx C σT d0) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .mul hv dp cp σ md) :
    ∀ c c', ClaimOf C.T (tLayout .mul C hv dp cp).n c → ClaimOf C.T (tLayout .mul C hv dp cp).n c' → RangesApart c c' →
      ∀ q, appendW .drow cp (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n c q →
        ¬ appendW .drow cp (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n c' q ∧
          ¬ (tLayout .mul C hv dp cp).Reads .drow q := by
  have X := tabCtx rfl h.toAppendCallPre J
  intro c c' _ _ hra q hw
  have ht := (rows_taskRegions (mul_rowsApart h hT hE hA J) (C.bytes .mul)).ranges X.hc.disjoint (tLayout .mul C hv dp cp).n
  obtain ⟨t, h1, h2, htn, hr⟩ := hw
  refine ⟨fun ⟨t', h1', h2', htn', hr'⟩ ↦ ht.disjoint t t' htn htn' (fun e ↦ ?_) q hr hr', fun hR ↦ ?_⟩
  · subst e
    unfold RangesApart at hra
    omega
  · obtain ⟨e, he1, -, hen, hrr⟩ := hr
    exact (mul_readsOff h hT hE hD J hR).1 e ((X.hc.pos_zero_le t).trans he1) hen hrr

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `MUL` table's dispatch from its opening `o`**, under the pool's contract (`xor_dispatch` for the `MUL` table), with
the result mutex free at the opening: with `MPubAt`'s own job witnesses (`MRaw` at `POOL`'s test `st`), the site is at the wait's
end in a state of the wait's invariant, the wait over, memory as `DrainEnd` says of the view `mview K0 C Sd o` (but for what the
pool's threads may write), the workers' entries as `Woken` says, all from the one dispatch; and there the release's start
(`MOut`) with the bytes it tests (`XVals`, `xpost_vals` from the view's). -/
theorem AtMOpen.dispatch {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtMOpen K0 rt S C m o) (hrf : ResultFree C o.data.dmem) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      MLoopEndAt rt S C m σT d0 m0 σL hv l ∧ MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st ∧
      MRaw rt S C m σT d0 σ hc cp dp dJ st.data ∧ Kept st.data.dmem (mview K0 C Sd o.data).dmem ∧
      (∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
        (mview K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q) ∧ PoolWay rt C m σ l (mview K0 C Sd o.data).dmem ∧
      rspOf (mview K0 C Sd o.data) = C.F - 8#64 ∧ reg (mview K0 C Sd o.data) .rdi = C.p ∧
      Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (K0 + mwaitOffset + 18) ∧
        Quiet.Inv (xwaitCtx C.p (mview K0 C Sd o.data)) (K0 + mwaitOffset) mwaitTable s ∧
        (∃ j, Waited C.p j s.data.dmem) ∧
        (∃ σ'' lines', DrainEnd Sd C.T (appendJob .drow (slot C.F 96) (Tbl.vt .mul) (tLayout .mul C hv dp cp).n) 0
          (appendEff .drow cp (C.bytes .mul) (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len
            (tLayout .mul C hv dp cp).n)
          (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l (mview K0 C Sd o.data)
          { mview K0 C Sd o.data with dmem := s.data.dmem } σ'' lines') ∧
        ProverAsm.Runtime.Woken C.T C.wp σ.thr (mview K0 C Sd o.data).dmem s.data.dmem ∧
        MOut K0 C.p C.F s ∧ XVals C.p s.data.dmem) o := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, hr13, hrbp, hguard, hvals, O, J1, J2⟩ :=
    AtMOpen.openJob (Sw := Sw) h hcode hbud ho
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hnw' : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  have J := (r.jobSt hP hE).1
  have hA := O.dispatchAt h hT
  have hcf := mul_confinedR h hT hE r.a r.dst J
  have hv0 := hvals hrf
  have hsp : rspOf (mview K0 C Sd o.data) + 8#64 = C.F := by rw [hrsp, BitVec.sub_add_cancel]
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
  have e : C.p = reg (mview K0 C Sd o.data) .rdi := O.site.rdi.symm
  refine ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, e.symm, ?_⟩
  refine (ClaimRunIn.dispatch hd hA
    (Drow.trampoline_in hpT rt h56 (tLayout .mul C hv dp cp) (Parts.tpos_consecutive (C.Q .mul) (C.start .mul)) (Tbl.vt .mul)
      C.cell)
    hcf (mul_hap h hT hE r.a r.dst J) J1 J2).mono fun s hst ↦ ?_
  rcases hst with hst | ⟨hpc, hI, hWt, hE', hwk⟩
  · exact hst.elim
  obtain ⟨hrsp', hr13', hrbp', hdf', h24⟩ := mul_wait_out hcode hI hpc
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
  have hout : MOut K0 C.p C.F s := {
    pc := by rw [hpc, Nat.add_assoc, mrel_out]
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

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.msrc_cell
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_rowsApart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_readsOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_confinedR
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_hap
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMOpen.dispatch
