module

public import ProverX64V3Clmul.Trace.Append.Body.JobDispatch
public import ProverX64V3Clmul.Trace.Append.Body.SetClear
public import ProverX64V3Clmul.Trace.Append.Body.SetOpening
public import ProverX64V3Clmul.Trace.Append.Body.SetRelease
public import ProverX64V3Clmul.Trace.SrowIn
public import ProverX64V3Clmul.Trace.Append.Body.SetDrop

/-!
# The `SET` table's dispatch under the pool's contract, from its opening (x86-64)

`AtDOpen.dispatch` for the `SET` table.

- `SPool.raw`: the job at `POOL`'s test (`SRaw`), from `SPool`'s own job witnesses.
- `SOpened`: what holds at the contract's view `sview K0 C Sd o` for the one opening `o`, on explicit job witnesses: the tasks'
  loop's end (`SLoopEndAt`), `POOL`'s test (`SPool`) and the job there (`SRaw`, `SPool`'s own witnesses: the runtime `σ`, the
  chunks `cp`, `dst` at `dp`), the view's memory against `POOL`'s test's, `PoolWayNew` at the view, its RSP and RDI, its poison bytes.
- `SDispatched`: the one dispatch's result at the wait's `out`, on the same witnesses: the release's start (`SOut`), the workers'
  array (`Woken`), `Pool::entry` closed (`Waited`) and the contract's `DrainEnd` to the runtime `σ2` and the lines `l2`.
- `AtSOpen.dispatch`: both, from `AtSOpen`, with the bytes that the release tests (`XVals`: the result mutex and the payload by
  `PoolWayFreeNew.result`). `Srow.trampoline_in` (for `tLayout .set`) and `ClaimRunIn.dispatch` are applied here once, on
  `set_opening`'s `Opening`, `job_viewJob`'s `JobOk` and invariant, `job_confinedR` and `job_hap`.

The trust boundary: `DrainEnd` and `Woken` are the pool's contract's (`DrainSpecMachine`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **The `SET` table's opening `o` with its job**, at the contract's view `sview K0 C Sd o` of `drain`'s call: the tasks' loop's
end, `POOL`'s test `st` and the job there; the view's memory keeps `st`'s mapped and is `st`'s but for the `Pool`, the return slot
at `F - 8` and the guard's word at `F + 160`; `PoolWayNew` at the view for the job's runtime `σ` and the loop's lines `l`; RSP and
RDI; the dispatch lock's poison byte `0` and the result mutex free there. -/
structure SOpened (K0 : Nat) (rt : Runtime) (S Sd : Nat) (C : CallG) (m : MachineData) (σT : RtState) (d0 : DataMem)
    (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat) (st : MachineState) (σ : RtState) (hc : VecHdr)
    (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (o : MachineData) : Prop where
  loop : SLoopEndAt rt S C m σT d0 m0 σL hv l
  pool : SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st
  raw : SRaw rt S C m σT d0 σ hc cp dp dJ st.data
  kept : Kept st.data.dmem (sview K0 C Sd o).dmem
  same : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 160) 8 q →
    (sview K0 C Sd o).dmem.get? q = st.data.dmem.get? q
  way : PoolWayNew rt C m σ l (sview K0 C Sd o).dmem
  rsp : rspOf (sview K0 C Sd o) = C.F - 8#64
  rdi : reg (sview K0 C Sd o) .rdi = C.p
  poison : WordAt (sview K0 C Sd o).dmem (C.p + BitVec.ofNat 64 540) 1 0
  result : ResultFree C (sview K0 C Sd o).dmem

/-- **The `SET` table's dispatch's result** at the wait's `out` `s`, from the view `sview K0 C Sd o`: the release's start, the
workers' array as `Woken` says, `Pool::entry` closed, and the pool contract's `DrainEnd` of the job's effect to the runtime `σ2`
and the lines `l2`. -/
structure SDispatched (K0 : Nat) (rt : Runtime) (Sd : Nat) (C : CallG) (hv : VecHdr) (l : Nat → BitVec 64 × Nat) (σ : RtState)
    (cp : Nat → BitVec 64) (dp : BitVec 64) (o : MachineData) (s : MachineState) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) :
    Prop where
  out : SOut K0 C.p C.F s
  woken : ProverAsm.Runtime.Woken C.T C.wp σ.thr (sview K0 C Sd o).dmem s.data.dmem
  waited : ∃ j, Waited C.p j s.data.dmem
  drain : DrainEnd Sd C.T (appendJob .srow (slot C.F 96) (Tbl.vt .set) (tLayout .set C hv dp cp).n) 0
    (appendEff .srow cp (tLayout .set C hv dp cp).bytes (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).len
      (tLayout .set C hv dp cp).n)
    (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l (sview K0 C Sd o) { sview K0 C Sd o with dmem := s.data.dmem } σ2 l2

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {σT σ σL : RtState} {d0 dJ : DataMem}
  {m0 : MachineData} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {l : Nat → BitVec 64 × Nat}

/-- **The `SET` job at `POOL`'s test** (`SRaw`), from `SPool`'s own job witnesses (`hA` to `hSs`). -/
theorem SPool.raw (h : AppendCallPre rt S Sw Sd C m) (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l) {K0 : Nat} {st s : MachineState}
    (hs : SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st)
    (hA : AState rt S m (setKr C m) (tblCtx C .set σT d0) σ hc cp (chunksOf (tblCtx C .set σT d0).E)
      (chunksOf (tblCtx C .set σT d0).E) dJ)
    (hD : DstOk (tblCtx C .set σT d0) σ hc cp dp dJ)
    (hKJ : Kept dJ s.data.dmem) (hSJ : SameOutside dJ s.data.dmem (fun q ↦ sJobW C.F q ∨ callSt C.F S q))
    (hXW : XWords C.F (chunksOf (tblCtx C .set σT d0).E) dp s.data.dmem)
    (hn24 : ∃ n, WordAt s.data.dmem (slot C.F 24) 8 n ∧ ∀ v, WordAt dJ (slot C.F 72) 8 v → n = v)
    (hKs : Kept s.data.dmem st.data.dmem) (hSs : SameOutside s.data.dmem st.data.dmem (InRange C.it 1)) :
    SRaw rt S C m σT d0 σ hc cp dp dJ st.data := by
  have hF : FrameFit S C.F := h.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (h.low_scr hl')
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hit1⟩ := hs
  have hwn := hE.2.2.2.1
  have ws : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt s.data.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun {o _} ho hw' ↦ hw'.of_agree fun i hi ↦ hSs _ fun hin ↦ by
      have e : slot C.F o + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
      exact itLow (e ▸ slot_range_low hF ho (inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)))
  obtain ⟨n0, hn0, hn0v⟩ := hn24
  have hn : n0 = (C.Q .set).idx (C.Q .set).P 0 := hn0v _ (hA.word hF (by omega) hwn)
  exact
    { a := hA
      dst := hD
      kept := fun p hp ↦ hKs p (hKJ p hp)
      same := fun q hq ↦ (hSs q fun hin ↦ hq (.inr (.inr hin))).trans
        (hSJ q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (.inl h')))
      words := ⟨ws (by omega) hXW.data, ws (by omega) hXW.dcap, ws (by omega) hXW.dptr, ws (by omega) hXW.dlen,
        ws (by omega) hXW.tasks, ws (by omega) hXW.dst⟩
      it1 := hit1
      n24 := hn ▸ ws (by omega) hn0 }

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The `SET` table's dispatch from its opening `o`**, under the pool's contract: with `SPool`'s own job witnesses
(`SOpened`), the site is at the wait's `out` with the one dispatch's result (`SDispatched`) and the bytes that the release tests
(`XVals`, the view's). -/
theorem AtSOpen.dispatch {KT : Nat} (hdr : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtSOpen K0 rt S C m o) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      SOpened K0 rt S Sd C m σT d0 m0 σL hv l st σ hc cp dp dJ o.data ∧
      Eventually (step1 Host.exe) (fun s ↦ XVals C.p s.data.dmem ∧
        ∃ σ2 l2, SDispatched K0 rt Sd C hv l σ cp dp o.data s σ2 l2) o := by
  obtain ⟨σT, d0, m0, σL, hv, l, σ, st, mL, hE, hs, wf, hd, hrspL, hdfL, hpc, h2, x⟩ := ho
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  -- `SPool`'s own job witnesses, once.
  obtain ⟨-, -, -, s, r15, hj, -, -, -, -, -, -, hKs, hSs, -⟩ := id hs
  obtain ⟨-, hc, cp, dp, dJ, hA, hD, hKJ, hSJ, hXW, hn24, -⟩ := hj
  have r := SPool.raw hP hE hs hA hD hKJ hSJ hXW hn24 hKs hSs
  have O := set_opening (Sw := Sw) h hcode hbud hE hs wf hd hrspL hdfL hpc h2 x
  obtain ⟨-, -, -, hrsp, hrdi, hr13, hrbp, -, -⟩ := sview_entry (K0 := K0) (Sd := Sd) x hdfL
  have hK := sview_kept (K0 := K0) (Sd := Sd) hd x
  have J := (r.toT hP hE).job
  obtain ⟨J1, J2⟩ := job_viewJob h hT hE.jobLoop hA hD J hK
    (fun q hp hq ↦ sview_agree h hT hd x q hp (hq.imp_right (JobFr.wide56 hP.frameFit))) hrsp O
  have hcf := job_confinedR h hT hE.jobLoop hA hD J
  have hguard := sview_guard (Sw := Sw) (Sd := Sd) (K0 := K0) h hT x hrspL hdfL
  have hvals := sview_vals (Sw := Sw) (Sd := Sd) (K0 := K0) h hT wf hd x hrspL hdfL
  refine ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, ⟨hE, hs, r, hK, sview_st hd x, O.way, hrsp, hrdi,
    wf.free.poison.of_agree (sview_pool h hT hd x (by omega) (by omega)), hvals.mutex, hvals.payload⟩, ?_⟩
  refine (ClaimRunIn.drained hdr (O.dispatchAt h hT)
    (Srow.trampoline_in hpT rt h56 (tLayout .set C hv dp cp) (Parts.tpos_consecutive (C.Q .set) (C.start .set))
      (Tbl.vt .set) C.cell)
    hcf (job_hap h hT hE.jobLoop hA hD J) J1 J2).mono fun s hst ↦ ?_
  rcases hst with hst | ⟨hpcS, hI, hWt, hDE, hwk⟩
  · exact hst.elim
  obtain ⟨hout, hvs⟩ := set_dispatch_out h hT hcode hrsp hrdi hr13 hrbp hguard hvals (O.dispatchAt h hT) hcf J1 hpcS hI hDE
  obtain ⟨σ2, l2, hDE⟩ := hDE
  rw [hrdi] at hWt
  exact ⟨hvs, σ2, l2, hout, hwk, hWt, hDE⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.dispatch
