module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.JobEndPooled
public import ProverX64V3Clmul.Trace.Append.Body.KecDispatch
public import ProverX64V3Clmul.Trace.Append.Body.KecFix
public import ProverX64V3Clmul.Trace.Append.Body.Ret
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.KecFix

/-!
# The end of `RowSet::append`, from the `KECCAK` table's entry to its return (x86-64)

- `KRaw.toT`, `kec_clG`: the `KECCAK` table's job for the shared end (`TRaw`), and what its end reads (`XClG`).
- `append_ret`: the return (block 783): the frame popped, the callee-saved registers restored, `retq`.
- `kec_end`: from `.LRowSetAppend_634` with the rows done by either path (`JobDone`), the end's writes (`kec_fix_run`), the two frees
  (`tab_frees`) and the return: `AppendRetOff`.
- `kec_finish`: from the `KECCAK` table's entry (`NextAt .jump .kec`), by either path, to `AppendRetOff`, or a stop.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

@[expose] public section

/-- At the return (`.LRowSetAppend_644`): region 0 the frame from `F - 8` through the entry's return address, RSP `F`. -/
def kretS : SState := init [232] [(.rsp, .ptr 0 8)]

end

sym_walk kRetW := run kecDropSeg (jumpTable kecDropSeg) [] 13 kretS

public section

/-- A loaded word is the word there, for mapped bytes. -/
theorem load_eq_word [Kraken.Labels] {env : Env} {r off : Nat} {a : BitVec 64}
    (ha : env.base r + BitVec.ofNat 64 off = a) (hmap : Mapped env.mem0 a 8) :
    env.load r off 8 = word env.mem0 a := by
  have hget : ∀ i < 8, env.mem0.get? (a + BitVec.ofNat 64 i) = some ((env.mem0.get? (a + BitVec.ofNat 64 i)).getD 0) :=
    fun i hi ↦ by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
      rw [hy]
      rfl
  unfold word Env.load
  rw [loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
  congr 3
  funext i
  rw [← ha, add_ofNat_add_ofNat]

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **`RowSet::append`'s return** (x86-64): from `.LRowSetAppend_644` with RSP the frame and the entry `m`'s saved registers and return
address in it, `retq` to the entry's return address, RSP 8 above the entry's, the callee-saved registers the entry's; memory unchanged. -/
theorem append_ret (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (K0 + b779Offset + 13)) (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false)
    (hsv : PSaved C.F m st.data.dmem) (hmap : Mapped st.data.dmem (C.F - 8#64) 232) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧ st'.data.df = false ∧
      st'.data.dmem = st.data.dmem) st := by
  have hF : FrameFit S C.F := h.frameFit
  have hrsp0 : rspOf m = slot C.F 216 := h.rsp
  have hnw : (C.F - 8#64).toNat + 232 ≤ 2 ^ 64 := by
    have := h.frameHi
    have := hF.lo
    rw [hF.fb]
    omega
  let env : Env := Env.ofMachine st.data [(C.F - 8#64, 232)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env kretS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hL : ∀ {o v : Nat}, WordAt st.data.dmem (slot C.F o) 8 v → env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun hw ↦ frame_load rfl rfl hw
  have hsl : ∀ r : Reg64, BitVec.ofNat 64 (reg m r).toNat = reg m r := fun r ↦ ofNat_toNat' _
  refine walk_then (kecDropSeg_placed hcode) kRetW hwf.toWFRo ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro st' ⟨hm', -, hpc'⟩
  refine .done _ ⟨?_, ?_, fun r hr ↦ ?_, hm'.df.trans hdf, hm'.dmem_eq hwf rfl⟩
  · refine hpc'.trans ?_
    show Int64.ofBitVec (env.load 0 224 8) = _
    have hmw : Mapped env.mem0 (slot C.F 216) 8 := fun i hi ↦ by
      have := hmap (224 + i) (by omega)
      rwa [slot_add C.F 216 i] at this
    rw [load_eq_word (by rw [show env.base 0 = C.F - 8#64 from rfl]; exact slot_eq C.F 216) hmw, retOf_eq_word, hrsp0]
    exact congrArg (fun x ↦ Int64.ofBitVec (BitVec.ofInt 64 (x.getD 0))) (loadInt_congr hsv.ret)
  · have e : reg st'.data .rsp = C.F - 8#64 + BitVec.ofInt 64 232 := hm'.regs .rsp _ rfl
    show reg st'.data .rsp = _
    rw [e, hrsp0]
    rw [show BitVec.ofInt 64 232 = 8#64 + (BitVec.ofNat 64 216 + 8#64) by decide, ← BitVec.add_assoc,
      BitVec.sub_add_cancel, slot, BitVec.add_assoc]
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs .rbx _ rfl).trans ((hL hsv.rbx).trans (hsl _))
    · exact (hm'.regs .rbp _ rfl).trans ((hL hsv.rbp).trans (hsl _))
    · exact (hm'.regs .r12 _ rfl).trans ((hL hsv.r12).trans (hsl _))
    · exact (hm'.regs .r13 _ rfl).trans ((hL hsv.r13).trans (hsl _))
    · exact (hm'.regs .r14 _ rfl).trans ((hL hsv.r14).trans (hsl _))
    · exact (hm'.regs .r15 _ rfl).trans ((hL hsv.r15).trans (hsl _))

section
variable {m0 : MachineData} {σL σT σ : RtState} {dT dJ : DataMem} {hv hc : VecHdr} {l : Nat → BitVec 64 × Nat}
  {cp : Nat → BitVec 64} {dp : BitVec 64} {md : MachineData}

/-- **The `KECCAK` table's job for the shared end** (`TRaw`): `KRaw` and its job's facts. -/
theorem KRaw.toT (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt .kec (tabKr .kec C m) rt S C m σT dT m0 σL hv l)
    (r : KRaw rt S C m σT dT σ hc cp dp dJ md) : TRaw .kec (tabKr .kec C m) rt S C m σT dT hv σ hc cp dp dJ md := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨hl, hle, hptr, hwn, hdone, g, hown, hit0, -, -, -, -, hhdr, -⟩ := id hE
  obtain ⟨J, offOf, itNL, hdrNL⟩ := r.toJobMem.jobSt h (fun _ ↦ cJobW_low hF (by omega))
    (fun _ hq ↦ slot_off_kjob hF (.inl (by omega)) hq) hl hle hptr hwn hdone g hown hit0 hhdr
  exact ⟨r.a, r.dst, r.kept, fun q hq ↦ r.same q fun h' ↦
    hq (h'.imp_left fun h' ↦ h'.elim (fun h' ↦ .inl (.inl h')) fun h' ↦ .inr ⟨rfl, h'⟩), r.words, r.it1, J, offOf, itNL, hdrNL⟩

/-- **What the `KECCAK` table's end reads**, at the job (`XClG`, its header `160` above the `RowSet`). -/
theorem kec_clG (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt .kec (tabKr .kec C m) rt S C m σT dT m0 σL hv l)
    (r : TRaw .kec (tabKr .kec C m) rt S C m σT dT hv σ hc cp dp dJ md) :
    XClG C.F C.sf (C.sf + BitVec.ofNat 64 Tbl.kec.H) hc.ptr C.it Tbl.kec.H (C.start .kec + (C.Q .kec).rowsBefore (C.Q .kec).P 0)
      (C.start .kec) (chunksOf (C.start .kec + (C.Q .kec).rowsBefore (C.Q .kec).P 0)) md.dmem := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨hl, -, -, -, -, g, -, -, hwtls, hwsf, hwend, -, hhdr, -⟩ := id hE
  exact tabClG h r.a hl g hhdr r.kept (fun q hlo hit ↦ r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (tJobW_low hF h')) fun h' ↦
    h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit) r.it1 r.job.la r.itNL r.hdrNL (r.frameW h (by omega) hwtls)
    (r.frameW h (by omega) hwsf) (r.frameW h (by omega) hwend)

/-- **The `KECCAK` table's end and `RowSet::append`'s return** (x86-64): from `.LRowSetAppend_634` with the rows done by either path
(`JobDone`, with the frame's words that the end reads) and, with two threads or more, the pool between two dispatches: the end's writes,
the two frees and the return, to `AppendRetOff` for the frees' last runtime and the lines `lF`. No other end. -/
theorem kec_end (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S)
    (hE : TLoopEndAt .kec (tabKr .kec C m) rt S C m σT dT m0 σL hv l)
    (r : TRaw .kec (tabKr .kec C m) rt S C m σT dT hv σ hc cp dp dJ md) {fr : Nat → Prop} {dM : DataMem} {σ2 : RtState}
    {lF : Nat → BitVec 64 × Nat} {st : MachineState} (jd : JobDone .kec rt S C m l σ md hv cp dp fr dM st.data.dmem σ2 lF)
    (hfr : ∀ o, fr o → o + 8 ≤ 168) (hfr' : ∀ o ∈ [8, 16, 56, 64, 80, 104, 112], fr o)
    (hwf : 2 ≤ C.T → PoolWayFreeNew rt C m σ2 lF st.data.dmem) (hpc : st.pc = Kraken.label! ".LRowSetAppend_634")
    (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σF, AppendRetOff rt S C m σF lF st') st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have w := fun o ho ↦ hfr' o ho
  have c := jd.clG h hE r (w 8 (by simp)) (w 16 (by simp)) (w 80 (by simp)) (kec_clG hP hE r)
  have hp := kecEndSeg_placed hcode
  refine (kec_fix_run hp (kecColdSeg_placed hcode) c (hpc.trans (hp.label rfl)) hrsp hdf).bind fun s1 h1 ↦ ?_
  have hrsp1 : reg s1.data .rsp = C.F := (kecF.view_rsp s1.data).symm.trans h1.1.2.1
  refine (tab_frees h hfree kecDropCode (kecDropSeg_placed hcode) hE r jd hfr (w 56 (by simp)) (w 64 (by simp)) (w 104 (by simp))
    (w 112 (by simp)) h1.mem ?_ hrsp1 h1.1.2.2.1).bind fun s2 ⟨σF, x⟩ ↦ ?_
  · refine h1.1.1.trans (congrArg Host.addrOf ?_)
    have : b773Offset + kecFC.iEnd = b779Offset + 2 := by decide
    omega
  -- The call's stack at the frees' end: the frame's part by `RsRt`, the saved registers' by `SavedAt`.
  have stk : ∀ q, low C.F S q ∨ InRange (C.F - 8#64) 232 q → (s2.data.dmem.get? q).isSome ∧ ¬ σF.own q ∧ ¬ InLive σF q := by
    rintro q (hq | hq)
    · exact x.rs.lowOk q hq
    · by_cases hq' : InRange (C.F - 8#64) 176 q
      · exact x.rs.lowOk q (low_of_frame hF hq')
      · refine x.out.off q ?_
        have := hF.lo
        have := hP.frameHi
        unfold upper slot InRange at *
        bv_omega
  refine (append_ret hcode hP x.pc x.rsp x.df x.out.saved fun i hi ↦ (stk _ (.inr (inRange_off0 hi (by decide)))).1).mono
    fun s3 ⟨hpc3, hrsp3, hreg3, hdf3, hd3⟩ ↦ ⟨σF, ?_⟩
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have ti := r.tabAt h hE (.inl hii)
  exact
    { pc := hpc3
      rsp := hrsp3
      regs := hreg3
      df := hdf3
      rtAt := by rw [hd3]; exact x.rs.rt
      threads := x.out.threads
      stk := fun q hq ↦ by rw [hd3]; exact stk q (AppendCallPre.scr_split hP hq)
      parts := fun b hb ↦ by
        rw [hd3]
        have o := x.out.foreign b (bp_foreign h hb)
        exact ⟨o.1, o.2.1⟩
      it := by
        rw [hd3]
        exact ⟨h1.mem.it0.of_agree fun i hi ↦ (x.tab _ (.inl (inRange_off0 hi (by decide)))).1, (x.tab _ (.inl hii)).2,
          x.notLive _ ti.1 ti.2.1 r.itNL⟩
      way := fun hT ↦ by
        rw [hd3]
        exact ⟨(hwf hT).keep (x.way hT) (x.pool hT), fun i hi hp hb ↦
          (x.out.foreign _ (bp_foreign h hb)).2.2 hT lF (x.way hT).tls i hi hp rfl⟩
      out := by rw [hd3]; exact x.out }

/-- **The `KECCAK` table's dispatch to `RowSet::append`'s return** (x86-64): from the table's entry (`NextAt .jump .kec`), for a call with
`AppendCallSite`, the pinned code placed, under the callees' contracts and the pool's: the tasks' loop, the resize, the copy and the job;
then the inline path or the pooled one; the end's writes, the two frees and the return. It ends at the entry's return address with
`AppendRetOff`, or at an allocation failure's entry (`Stp`). -/
theorem kec_finish {Stp : MachineState → Prop} [AllocEnds Stp] {KT : Nat} (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hcode : Placed code K0)
    (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code KT) (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame)
    {st : MachineState} {σF : RtState} (hs : NextAt .jump .kec (K0 + b651Offset) rt S C m σF l st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ (σ' : RtState) (l' : Nat → BitVec 64 × Nat), AppendRetOff rt S C m σ' l' st')
      st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  refine (kec_next_tasks (Stp := Stp) hcode hgrow h hs).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | h1
  swap
  · exact .done _ (.inl h1)
  obtain ⟨σT, hv, hl, hfr, hdone, hev⟩ := kec_end_pub (Stp := Stp) hcode hmal hres h h1
  have hE := h1.loopOf hl hfr hdone
  have hw0 := h1.2.2.2.2.2.2
  refine hev.bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨σ, hc, cp, dp, dJ, r, hrsp, hdf, -, hway, hcut⟩ | h2
  swap
  · exact .done _ (.inl h2)
  have rT := r.toT hP hE
  rcases hcut with ⟨hpc, -, hT⟩ | ⟨hpc, -⟩
  · -- The pooled path.
    refine (kec_dispatch hd h hcode hpT h56 hbud hT hE.jobLoop hE.2.1 (hw0 hT).1 r rT.job (hway hT) hpc hrsp hdf).bind
      fun s3 ⟨hpc3, mv, dout, σ2, l2, k⟩ ↦ ?_
    have jd := jobDone_pooled h hT hE rT (gs := 88) (gn := 4) (by omega) k.kept k.same k.way k.rsp k.rdi rfl k.drain k.woken k.rel
    have f := job_relFree h hT hE.jobLoop r.a rT.job k.way k.rsp k.rdi k.poison k.result rfl k.drain k.waited k.rel
    exact (kec_end hcode h hfree hE rT jd (fun _ ho ↦ ho.1) (by simp) (fun _ ↦ ⟨jd.way hT, f.1, f.2.1, f.2.2⟩) hpc3 k.rel.rsp
      k.rel.df).mono fun _ ⟨σ', x⟩ ↦ .inr ⟨σ', l2, x⟩
  · -- The inline path.
    refine (kec_inline hcode hP r rT.job rT.off rT.itNL hpc hrsp hdf).bind fun s3 ⟨⟨hpc3, hrsp3, hdf3, hk, hm⟩, _⟩ ↦ ?_
    have jd := jobDone_inline h hE rT hk hm
    refine (kec_end hcode h hfree hE rT jd (fun _ ho ↦ by omega) (by simp) (fun hT ↦ ?_) hpc3 hrsp3 hdf3).mono
      fun _ ⟨σ', x⟩ ↦ .inr ⟨σ', l, x⟩
    -- The `Pool`'s bytes are none of the rows' or the frame's.
    refine (job_poolFree h hT hE.jobLoop (fun _ ↦ cJobW_low hF (by omega)) r.toJobMem (hw0 hT).1 (hway hT)).keep (jd.way hT)
      fun q hq ↦ ?_
    exact (hm q fun hsc ↦ pool_notLow h hT hq (slot_range_low hF (by omega) (xSpillM_scratch.mp hsc))).trans
      (doneTo_out (jobCtx hP rT.job).hc (rT.offRows fun hq' ↦ ((rT.tabAt h hE hq').2.2.2.1 hT).1.1 ⟨hT, .inl hq⟩) 0 _ 0 _)

end

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_ret
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_clG
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_end
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_finish
