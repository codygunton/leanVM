module

public import ProverX64V3Clmul.Trace.Append.Body.JobDispatch
public import ProverX64V3Clmul.Trace.Append.Body.KecJob
public import ProverX64V3Clmul.Trace.Append.Body.KecPooled
public import ProverX64V3Clmul.Trace.KrowIn

/-!
# The `KECCAK` table's pooled dispatch with its job (x86-64)

`kec_dispatch`: from `POOL`'s test (block 701) with the job there (`KRaw`), under the pool's contract, to `.LRowSetAppend_634` (the
fix-up's start): the lock, the guard and the window (`kec_open`), the one dispatch of the job by `Rows<Krow>::append`'s trampoline
(`Krow.trampoline_in`, through `ClaimRunIn.dispatch` with the job's bytes and claims of `JobDispatch`), the release (`kec_release`).
`KDispatched`: its result, from the view of `drain`'s call, which keeps the test's memory but for the `Pool`, the return slot and the
guard's flag.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **The `KECCAK` dispatch's result at `.LRowSetAppend_634`** (`st'`), for the job's runtime `σ`, the loop's lines `l` and `POOL`'s test's
memory `d`: `drain`'s call's view `md` (its memory `d` but for the `Pool`, the return slot at `F - 8` and the flag at `F + 88`; `PoolWayNew`
there, the lock's and the mutex's poison bytes and the payload `0`); the wait's end's memory `dout` with the workers' array as `Woken` says, `Pool::entry` closed and the pool contract's `DrainEnd` of
the job's effect to the runtime `σ2` and the lines `l2`; and the release's writes from there. -/
structure KDispatched (rt : Runtime) (Sd : Nat) (C : CallG) (m : MachineData) (hv : VecHdr) (l : Nat → BitVec 64 × Nat) (σ : RtState)
    (cp : Nat → BitVec 64) (dp : BitVec 64) (d : DataMem) (md : MachineData) (dout : DataMem) (σ2 : RtState)
    (l2 : Nat → BitVec 64 × Nat) (st' : MachineData) : Prop where
  kept : Kept d md.dmem
  same : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 88) 4 q →
    md.dmem.get? q = d.get? q
  way : PoolWayNew rt C m σ l md.dmem
  rsp : rspOf md = C.F - 8#64
  rdi : reg md .rdi = C.p
  poison : WordAt md.dmem (C.p + BitVec.ofNat 64 540) 1 0
  result : ResultFree C md.dmem
  woken : ProverAsm.Runtime.Woken C.T C.wp σ.thr md.dmem dout
  waited : ∃ j, Waited C.p j dout
  drain : DrainEnd Sd C.T (appendJob .krow (slot C.F 96) (Tbl.vt .kec) (tLayout .kec C hv dp cp).n) 0
    (appendEff .krow cp (tLayout .kec C hv dp cp).bytes (tLayout .kec C hv dp cp).pos (tLayout .kec C hv dp cp).len
      (tLayout .kec C hv dp cp).n)
    (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md { md with dmem := dout } σ2 l2
  rel : XRelL .r12 C.p C.F dout st'

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 KT : Nat} {m0 : MachineData} {σL σT σ : RtState}
  {dT dJ : DataMem} {hv hc : VecHdr} {l : Nat → BitVec 64 × Nat} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **The `KECCAK` table's pooled dispatch** (x86-64): from `POOL`'s test with the job there, two threads or more and the pool between two
dispatches at the tasks' loop's start, under the pool's contract, to `.LRowSetAppend_634` with `KDispatched`. No other end. -/
theorem kec_dispatch (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0)
    (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code KT) (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame)
    (hT : 2 ≤ C.T) (hE : JobLoop .kec (tabKr .kec C m) rt S C m σT dT m0 σL hv l)
    (hle : (C.Q .kec).idx (C.Q .kec).P 0 ≤ hv.cap.toNat) (hwf : PoolWayFreeNew rt C m σL l m0.dmem) {st : MachineState}
    (r : KRaw rt S C m σT dT σ hc cp dp dJ st.data) (J : JobSt S C m .kec hv dp cp σ st.data)
    (hw : PoolWayNew rt C m σ l st.data.dmem) (hpc : st.pc = Host.addrOf (K0 + b701Offset)) (hrsp : reg st.data .rsp = C.F)
    (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_634" ∧
      ∃ md dout σ2 l2, KDispatched rt Sd C m hv l σ cp dp st.data.dmem md dout σ2 l2 st'.data) st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have wf := job_poolFree h hT hE (fun _ ↦ cJobW_low hF (by omega)) r.toJobMem hwf hw
  refine (kec_open hcode h hT wf (fun q hq ↦ (r.a.rs.lowOk q hq).2.1) r.n hpc hrsp hdf).bind fun o ⟨mL, ho⟩ ↦ ?_
  have O := kec_opening h hcode hbud ho (job_room h hT hE hle)
  have hK := ho.view_kept (Sd := Sd) kecSite_ok
  have hsm := ho.view_st (Sd := Sd) kecSite_ok
  obtain ⟨-, -, -, hrspV, hrdi, -⟩ := ho.entry (Sd := Sd) kecSite_ok
  -- The job's frame words are off the return slot and the guard's flag.
  have hag : ∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → (¬ low C.F S q ∨ JobFr C.F q) →
      (kecSite.view K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q := fun q hp hq ↦ by
    refine hsm q (fun hq' ↦ hp ⟨hT, .inl hq'⟩) (fun hr ↦ ?_) fun hg ↦ ?_
    · rcases hq with hq | hq
      · exact hq (low_of_frame hF (inRange_le hr (by omega)))
      · have := hF.lo
        have := hF.hi
        unfold JobFr InRange slot at *
        bv_omega
    · have hg : InRange (slot C.F 88) 4 q := hg
      rcases hq with hq | hq
      · exact hq (slot_range_low hF (by omega) hg)
      · have hh := hF.hi
        have e64 := hF.slot_toNat (o := 64) (by omega)
        have e88 := hF.slot_toNat (o := 88) (by omega)
        have e96 := hF.slot_toNat (o := 96) (by omega)
        unfold JobFr at hq
        rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)] at hq
        rw [Sym.inRange_iff (by omega)] at hg
        omega
  obtain ⟨J1, J2⟩ := job_viewJob h hT hE r.a r.dst J hK hag hrspV O
  have hA := O.dispatchAt h hT
  have hcf := job_confinedR h hT hE r.a r.dst J
  refine (ClaimRunIn.drained hd hA
    (Krow.trampoline_in hpT rt h56 (tLayout .kec C hv dp cp) (Parts.tpos_consecutive (C.Q .kec) (C.start .kec)) (Tbl.vt .kec) C.cell)
    hcf (job_hap h hT hE r.a r.dst J) J1 J2).bind fun s hs ↦ ?_
  rcases hs with hs | ⟨hpcS, hI, hWt, hDE, hwk⟩
  · exact hs.elim
  rw [hrdi] at hWt
  obtain ⟨σ2, l2, hDE⟩ := hDE
  exact (kec_release h hcode ho hA hcf J1 hpcS hI ⟨σ2, l2, hDE⟩).mono fun st' ⟨h1, h2⟩ ↦
    ⟨h1, _, _, σ2, l2, hK, hsm, O.way, hrspV, hrdi, wf.free.poison.of_agree (ho.view_pool kecSite_ok h (by omega) (by omega)),
      ⟨(ho.vals kecSite_ok h).mutex, (ho.vals kecSite_ok h).payload⟩, hwk, hWt, hDE, h2⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_dispatch
