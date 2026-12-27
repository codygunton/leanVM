module

public import ProverX64V3Clmul.Trace.Append.Body.DrowOpenJob
public import ProverX64V3Clmul.Trace.Drow
public import ProverX64V3Clmul.Trace.Append.Body.XRelJoin

/-!
# A `.drow` table's dispatch under the pool's contract, from its opening (x86-64)

`AtDOpen.dispatch`: from `AtDOpen.openJob`'s one opening and job, its claims `Confined` to their rows and the reads (`job_confinedR`)
and apart (`job_hap`), the generic trampoline (`Drow.trampoline_in` for `tLayout D.t`) and `ClaimRunIn.dispatch`, applied once.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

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
  have hcf := job_confinedR h hT hE.jobLoop r.a r.dst J
  have hap := job_hap h hT hE.jobLoop r.a r.dst J
  rw [hX.tab.kind] at hcf hap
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
    hcf hap J1 J2).mono fun s hst ↦ ?_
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

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.dispatch
