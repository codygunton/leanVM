module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.JobEnd
public import ProverX64V3Clmul.Trace.Append.Body.TabRaw
public import ProverX64V3Clmul.Trace.Append.Body.KecEntry
public import ProverX64V3Clmul.Trace.Append.Body.KecRsz
public import ProverX64V3Clmul.Trace.Append.Body.KecLoopIn
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.KecRsz
public meta import ProverX64V3Clmul.Trace.Append.Body.JobHead

/-!
# The `KECCAK` table's job, `IN_TASK`'s test and inline path (x86-64)

- `kec_end_pub`: from the tasks' end (`TabEndAt .kec`), under `malloc`'s and `do_reserve_and_handle`'s contracts, the resize, the copy,
  the job's head (`IN_TASK`'s address in R15, the task count at `F + 128`) and `IN_TASK`'s test: to the inline path
  (`.LRowSetAppend_603`) or `POOL`'s test (block 701), with the job there (`KRaw`); or a stop (`count_end_pub`).
- `KRaw.jobSt`, `KRaw.ctx`: the job's facts and the inline loop's context there.
- `kec_inline`: the inline path, every task's rows written, to `.LRowSetAppend_634` (`KDoneL`), `IN_TASK` still `1`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

@[expose] public section

/-- The `KECCAK` table's job and the head of its publication, blocks 697 (`.LRowSetAppend_577`) to 701 (`POOL`'s test). -/
def kecPubSeg : List Directive :=
  b697 ++ (b698 ++ (b699 ++ (b700 ++ (b701))))

theorem kecPubSeg_in_code : kecPubSeg.IsInfixAt code b697Offset := by
  have h700 := isInfixAt_append_of' b700_in_code b700_next b701_in_code
  have h699 := isInfixAt_append_of' b699_in_code b699_next h700
  have h698 := isInfixAt_append_of' b698_in_code b698_next h699
  exact isInfixAt_append_of' b697_in_code b697_next h698

theorem kecPubSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed kecPubSeg (K + b697Offset) :=
  Placed.infix hp kecPubSeg_in_code (append_ne_nil (ne_nil_of_length b697_length (by decide)))

/-- The job is the resize segment's directive 199 and block 697's first. -/
theorem kecJob_eq : b663Offset + 199 = b697Offset := rfl

/-- `POOL`'s test is directive 26 of the publication's segment and block 701's first. -/
theorem kecPool_eq : b697Offset + 26 = b701Offset := rfl

section
variable [Host]

/-- **The `KECCAK` table's job after `IN_TASK`'s set, at the memory `md`** (`JobMem`): its head writes the job's words and the task
count at `F + 128`, which is there. -/
structure KRaw (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState) (dT : DataMem) (σ : RtState)
    (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) : Prop
    extends JobMem .kec (tabKr .kec C m) (cJobW 128 C.F) rt S C m σT dT σ hc cp dp dJ md where
  n : WordAt md.dmem (slot C.F 128) 8 ((C.Q .kec).idx (C.Q .kec).P 0)

end

end

-- The job's head, from the job to `IN_TASK`'s test; the test, to `POOL`'s test or out.
sym_walk kJobW := run kecTab.seg (jumpTable kecTab.seg) [212] 199 frS
sym_walk kPubW := run kecPubSeg (jumpTable kecPubSeg) [26] 13 (pubSR .r15)

public section

/-- The leaves of `IN_TASK`'s test pass `job_pub`'s check. -/
theorem kecPub_check {Ls : List Leaf} (hw : run kecPubSeg (jumpTable kecPubSeg) [26] 13 (pubSR .r15) = some Ls) :
    ∀ lf ∈ Ls, PubCheck .r15 [] 128 ".LRowSetAppend_603" 26 lf := by
  rw [kPubW] at hw
  cases hw
  decide

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The `KECCAK` table's resize, copy and job's head** (x86-64): from the resize's start to `IN_TASK`'s test, or a stop. -/
theorem kec_job_head {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S)
    {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx} {st : MachineState} (hy : RHyp S X.F K X.hb) (hx : RFacts kecTab X)
    (hi : RInit rt S m0 K X X.d0) (h : RStart (K0 + b663Offset) X st) :
    Eventually (step1 Host.exe) (fun st' ↦ CountAt (K0 + b697Offset + 13) 128 .r15 rt S m0 K X st' ∨ Stp st') st := by
  refine (kec_to_job (Stp := Stp) hcode hmal hres hy hx hi h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpc, σ, hc, cp, dp, a, hd, hrsp, hdf, hrax, hr13, -⟩ | h1
  swap
  · exact .done _ (.inr h1)
  refine (job_head (kecTab_at hcode).seg kJobW (rc := .rbx) (o := 128) (by decide) (by omega) hy hpc a hd
    ((kecC.view_rsp _).symm.trans hrsp) hdf ((kecC.view_reg _ .rax).symm.trans hrax) ((kecC.view_reg _ .r13).symm.trans hr13)).mono
    fun st' ⟨hpc', dJ, a', d', hk, hsm, hw, hn, h1, h2, _, hr⟩ ↦ .inl ⟨hpc'.trans ?_, σ, hc, cp, dp, dJ, a', d', hk, hsm, hw, hn,
      h1, h2, (hr .r15 8 X.tls.toNat rfl (by omega) (a'.word hy.frame (by omega) hx.wtls)).trans (ofNat_toNat' _)⟩
  rw [← kecJob_eq]
  exact congrArg Host.addrOf (by omega)

/-- **From the `KECCAK` table's tasks' end to its `IN_TASK` test and beyond** (x86-64), for a call with `AppendCallSite`, the pinned
code placed at `K0`, under `malloc`'s and `do_reserve_and_handle`'s contracts: the loop's end (`LoopRt`, `TFrame`, `DoneAt` at the
runtime `σT`); then the job (`KRaw`) at `POOL`'s test (block 701) with two tasks and two threads at least, or at the inline path
(`.LRowSetAppend_603`), with two threads or more `PoolWayNew` for the lines `l`; or a stop. -/
theorem kec_end_pub {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S)
    (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState}
    (hE : TabEndAt .kec (K0 + b651Offset) rt S C m m0 σL l st) :
    ∃ σT hv, LoopRt rt S m0 σL m0.dmem C.F (PartsBytes Tbl.kec.H (C.Q .kec)) (fun _ ↦ False) [] σT hv st.data.dmem ∧
      TFrame .kec (C.Q .kec) C.F C.it C.sf hv ((C.Q .kec).idx (C.Q .kec).P 0)
        (C.start .kec + (C.Q .kec).rowsBefore (C.Q .kec).P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr (C.Q .kec) (C.start .kec) (C.Q .kec).P 0 ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ σ hc cp dp dJ,
        KRaw rt S C m σT st.data.dmem σ hc cp dp dJ st'.data ∧ reg st'.data .rsp = C.F ∧ st'.data.df = false ∧
        ¬ σ.own C.it ∧ (2 ≤ C.T → PoolWayNew rt C m σ l st'.data.dmem) ∧
        ((st'.pc = Host.addrOf (K0 + b701Offset) ∧ 2 ≤ (C.Q .kec).idx (C.Q .kec).P 0 ∧ 2 ≤ C.T) ∨
          (st'.pc = Kraken.label! ".LRowSetAppend_603" ∧ ((C.Q .kec).idx (C.Q .kec).P 0 < 2 ∨ C.T < 2)))) ∨ Stp st') st := by
  have hT := kecTab_at hcode
  obtain ⟨σT, hv, h1, h2, h3, h4⟩ := count_end_pub (Stp := Stp) h (t := .kec) (T := kecTab) rfl rfl
    (((kecTSeg_placed hcode).label (j := Tbl.kec.iEnd) rfl).symm.trans (hT.seg.label (j := 0) rfl)) (o := 128) (by omega)
    (fun hy hx hi hst ↦ kec_job_head (Stp := Stp) hcode hmal hres hy hx hi hst) (kecPubSeg_placed hcode) kPubW (kecPub_check kPubW) hE
  refine ⟨σT, hv, h1, h2, h3, h4.mono fun st' h' ↦ h'.imp_left ?_⟩
  rintro ⟨σ, hc, cp, dp, dJ, r, hn, g1, g2, g3, g4, hpc⟩
  refine ⟨σ, hc, cp, dp, dJ, ⟨r, hn⟩, g1, g2, g3, g4, hpc.imp_left fun ⟨e, x⟩ ↦ ⟨e.trans ?_, x⟩⟩
  rw [← kecPool_eq, Nat.add_assoc]

omit [Host] in
/-- A frame's word that the `KECCAK` table's job's head does not write: neither the job's words nor the count. -/
theorem slot_off_kjob {F q : BitVec 64} (hF : FrameFit S F) {o n : Nat} (hon : o + n ≤ 96 ∨ (152 ≤ o ∧ o + n ≤ 168))
    (hq : InRange (slot F o) n q) : ¬ cJobW 128 F q ∧ ¬ callSt F S q := by
  obtain ⟨h1, h2⟩ := slot_off_job hF (hon.imp_right .inr) hq
  refine ⟨fun h' ↦ h'.elim h1 fun h' ↦ ?_, h2⟩
  have hh := hF.hi
  have eo := hF.slot_toNat (o := o) (by omega)
  have e128 := hF.slot_toNat (o := 128) (by omega)
  rw [Sym.inRange_iff (by omega)] at hq h'
  omega

/-- **The `KECCAK` table's job's facts after `IN_TASK`'s set** (`JobMem.jobSt`), from its tasks' end (`TabEndAt`'s parts). -/
theorem KRaw.jobSt (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : MachineData} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} (hl : LoopRt rt S m0 σL m0.dmem C.F (PartsBytes Tbl.kec.H (C.Q .kec)) (fun _ ↦ False) [] σT hv dT.dmem)
    (hfr : TFrame .kec (C.Q .kec) C.F C.it C.sf hv ((C.Q .kec).idx (C.Q .kec).P 0)
      (C.start .kec + (C.Q .kec).rowsBefore (C.Q .kec).P 0) dT)
    (hdone : DoneAt dT.dmem hv.ptr (C.Q .kec) (C.start .kec) (C.Q .kec).P 0) (g : TabGap .kec S C m m0 σL (tabKr .kec C m))
    (hown : ¬ σL.own C.it) (hit0 : WordAt m0.dmem C.it 1 0) (hhdr : ∀ q, C.Hdr .kec q → m0.dmem.get? q = m.dmem.get? q)
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData}
    (r : KRaw rt S C m σT dT.dmem σ hc cp dp dJ md) :
    JobSt S C m .kec hv dp cp σ md ∧
      (∀ q, ¬ InLive σ q → OffRows .krow (tLayout .kec C hv dp cp) q) ∧ ¬ InLive σ C.it ∧
      (∀ q, C.Hdr .kec q → ¬ InLive σ q) := by
  have hF : FrameFit S C.F := h.frameFit
  exact r.toJobMem.jobSt h (fun _ ↦ cJobW_low hF (by omega)) (fun _ hq ↦ slot_off_kjob hF (.inl (by omega)) hq) hl hfr.le hfr.ptr
    hfr.wn hdone g hown (by have := hit0.1 0 (by decide); rwa [add_ofNat_zero] at this) hhdr

/-- **The `KECCAK` inline loop's context** at the job's memory (`tabCtxK`), the count at `F + 128` in no row. -/
theorem KRaw.ctx (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {hv : VecHdr} {σ : RtState}
    {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData}
    (r : KRaw rt S C m σT dT σ hc cp dp dJ md) (J : JobSt S C m .kec hv dp cp σ md)
    (offOf : ∀ q, ¬ InLive σ q → OffRows .krow (tLayout .kec C hv dp cp) q) :
    KecCtx (tLayout .kec C hv dp cp) C.F md where
  toKCtx := tabCtxK (k := .krow) rfl (by decide) (by decide) h J
  hi := h.frameFit.hi
  n := r.n
  noff i hi := offOf _ (J.lowOk _ (slot_range_low h.frameFit (o := 128) (n := 8) (by omega) (inRange_off0 hi (by decide)))).2

/-- **The `KECCAK` table's inline path** (x86-64): from `.LRowSetAppend_603` with the job there (`KRaw`, its facts), every task's rows
written, to `.LRowSetAppend_634` (`KDoneL`), `IN_TASK` still `1`. No contract is called. -/
theorem kec_inline (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {hv : VecHdr}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {st : MachineState}
    (r : KRaw rt S C m σT dT σ hc cp dp dJ st.data) (J : JobSt S C m .kec hv dp cp σ st.data)
    (offOf : ∀ q, ¬ InLive σ q → OffRows .krow (tLayout .kec C hv dp cp) q) (itNL : ¬ InLive σ C.it)
    (hpc : st.pc = Kraken.label! ".LRowSetAppend_603") (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ KDoneL (tLayout .kec C hv dp cp) C.F st.data st' ∧ WordAt st'.data.dmem C.it 1 1) st := by
  have hp := kecInSeg_placed hcode
  have hctx := r.ctx h J offOf
  refine (kec_loop hp hctx rfl (hpc.trans (hp.label rfl)) hrsp hdf).mono fun st' h' ↦ ⟨h', r.it1.of_agree fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  rw [add_ofNat_zero, h'.2.2.2.2 C.it fun hsc ↦ h.itLow (slot_range_low (o := 32) (n := 24) h.frameFit (by omega)
    (inRange_le (N := 24) (xSpillM_scratch.mp hsc) (by omega)))]
  exact doneTo_out hctx.hc (offOf _ itNL) 0 _ 0 st.data.dmem

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_end_pub
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.KRaw.jobSt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_inline
