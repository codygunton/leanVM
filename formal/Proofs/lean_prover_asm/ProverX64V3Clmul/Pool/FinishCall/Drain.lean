module

public import ProverX64V3Clmul.Pool.FinishCall.Wake

/-!
# The fixups' job published in `segments::run`, to `drain`'s call (x86-64)

- `pub_call`: past the wake loop (`L591`, `3772`), `drain(p)` called with its precondition for the
  fixups' job (`DCall`: `DrainPre`, the runtime's state, memory changed only in `pubW`).
- `pub_inline`: the inline path (`L606`, `3839`): the trampoline called on `[0, n)`, or, with no
  chunks, on to `L608` (`3849`).
- `pub_spec`: from the publication (`L583`, `3728`), under `PHyp` and, for two threads or more, a
  pool (`PPool`, with any further facts `Q` of it), and `syscall`'s futex wake: `drain`'s call (`DCall`) or the inline path
  (`PInline`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace (add_ofInt_zero ult_apply eq_apply)
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll)

@[expose] public section

section
variable [Kraken.Labels]

/-- What the publication writes, from the job's memory `d`: the frame's word at `lo` (the lock's
address), the pool, the started workers' parker words, the futex wake's stack and the return slot. -/
def pubW (lo : Nat) (R : BitVec 64) (Sw : Nat) (p wp : BitVec 64) (T : Nat) (d : DataMem)
    (q : BitVec 64) : Prop :=
  InRange (R + BitVec.ofNat 64 lo) 8 q ∨ InRange p poolBytes q ∨ Parkers wp T d q ∨ wakeSt R Sw q

end

section
variable [Host]

/-- **At `drain`'s call**, `drain(p)`: the return address directive `ret`, RSP the return slot,
`drain`'s precondition for the job `J` with the counter at `0`, the `Pool` as the join reads it
(`JoinAt`), R13 the lock's flag `0`, the runtime's state, the lock's address in the frame at `lo`;
memory kept from the job's `d`, changed only in `pubW`, the `Pool` only at the publication's offsets
(`PubOff`), the workers' array not. -/
def DCall (k Sd ret lo : Nat) (J : Job) (rt : Runtime) (σ : RtState) (R cell : BitVec 64)
    (p wp : BitVec 64) (T w0 Sw : Nat) (d : DataMem) (st : MachineState) : Prop :=
  st.pc = Kraken.label! drainLabel ∧ retOf st.data = Host.addrOf (k + ret) ∧
    reg st.data .rsp = R - 8#64 ∧ reg st.data .rdi = p ∧ reg st.data .r13 = 0#64 ∧
    reg st.data .rbp = p ∧ JoinAt p st.data.dmem ∧ DrainPre Sd T J cell 0 w0 st.data ∧
    RtAt rt σ st.data.dmem ∧
    WordAt st.data.dmem (R + BitVec.ofNat 64 lo) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat ∧
    Kept d st.data.dmem ∧ SameOutside d st.data.dmem (pubW lo R Sw p wp T d) ∧
    (∀ i < poolBytes, ¬ PubOff i →
      st.data.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) ∧
    ∀ q, InRange wp (workerBytes * T) q → st.data.dmem.get? q = d.get? q

/-- **The inline path's end**, from the job's memory `d`: with no chunks (`L = 0`), at `L608`
(`3849`), memory and RSP as before; else at the trampoline, called on `[0, n)` (RDI the environment
`R + 704`, RSI `0`, RDX `n`) with the return address directive `3847`, memory changed only in the
return slot. At `L608` RAX is the frame's word at `64`. -/
def PInline (k : Nat) (R : BitVec 64) (n L : Nat) (d : DataMem) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 3849) ∧ L = 0 ∧ st.data.dmem = d ∧ reg st.data .rsp = R ∧
    st.data.df = false ∧ ∀ v, WordAt d (R + 64#64) 8 v → reg st.data .rax = BitVec.ofNat 64 v) ∨
  (st.pc = Kraken.label! finishFixupsTrampoline ∧ 0 < L ∧ retOf st.data = Host.addrOf (k + 3847) ∧
    reg st.data .rsp = R - 8#64 ∧ reg st.data .rdi = R + 704#64 ∧ reg st.data .rsi = 0#64 ∧
    reg st.data .rdx = BitVec.ofNat 64 n ∧ st.data.df = false ∧ Kept d st.data.dmem ∧
    SameOutside d st.data.dmem (InRange (R - 8#64) 8))

end

/-! ## The wake loop's context -/

section
variable [Kraken.Labels]

/-- The wake loop's context from the publication's hypotheses, at the lock's end `m1`; the workers'
array as at the job's start. -/
theorem wctx_of {vt tr vt' : Label} {lo : Nat} (hlo : lo + 8 ≤ 2448) {rt : Runtime} {S Sw Sd : Nat}
    {R it cell p wp : BitVec 64} {T w0 n : Nat}
    {σ : RtState} {d : DataMem} (hy : PHyp vt tr rt S Sw Sd R it cell T w0 σ d)
    (hpp : PPool vt' S R it cell p wp T σ d) (hT : 2 ≤ T) {m1 : MachineData}
    (hl : LockOut lo vt R p wp T n d m1) :
    (∀ q, InRange wp (workerBytes * T) q → m1.dmem.get? q = d.get? q) ∧ WCtx S Sw R p wp T m1.dmem := by
  have hF := hy.frame
  have hpool := hpp.pre.pool
  have harrM := PoolAt.array hpool
  have hpb := PoolAt.bytes hpool
  have h80 : ∀ q, InRange (R + BitVec.ofNat 64 lo) 8 q → stk R S q := fun q hq ↦
    hF.win_stk (lo := lo) hlo (by decide) hq
  have harr : ∀ q, InRange wp (workerBytes * T) q → m1.dmem.get? q = d.get? q := fun q hq ↦
    hl.same q fun h ↦ h.elim (fun h ↦ hpp.lowPool q ⟨hT, .inr (.inl hq)⟩ (h80 q h))
      (fun h ↦ not_inRange_of_apart hpp.pre.workers hpb.2 harrM.2 hq h)
  have hs : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := hy.rt.2.2.1 "syscall" hs
  have gotStk : ∀ i < 8, ¬ stk R S (gotAddr "syscall" + BitVec.ofNat 64 i) := hy.got "syscall" hs
  have gotPool : ∀ i < 8, ¬ PoolMem p wp T d (gotAddr "syscall" + BitVec.ofNat 64 i) :=
    hpp.pre.got "syscall" hs
  have hpk : ∀ q, Parkers wp T m1.dmem q → Parkers wp T d q := fun q ⟨i, hi, ho, hin⟩ ↦
    ⟨i, hi, once_congr hi (fun q hq ↦ (harr q hq).symm) ho, by rwa [parkerOf_congr hi harr] at hin⟩
  refine ⟨harr, hF, hy.sw, hpp.pre.wakeOk.of_agree harr, fun i hi ↦ hl.kept _ (harrM.1 i hi),
    fun q hq ↦ hl.kept _ (hy.lowOk q hq).1, fun q hq ↦ hpp.lowPool q ⟨hT, .inr (.inl hq)⟩,
    fun i hi ho j hj ↦ ?_, fun i hi ho j hj ↦ ?_,
    mul24_lt (by have := harrM.2; unfold NoWrap workerBytes at this; omega),
    hgot.1.of_agree fun i hi ↦ hl.same _ fun h ↦
      h.elim (fun h ↦ gotStk i hi (h80 _ h)) (fun h ↦ gotPool i hi ⟨hT, .inl h⟩),
    hgot.2.1, gotStk, fun i hi h ↦ gotPool i hi ⟨hT, .inr (.inl h)⟩,
    fun i hi h ↦ gotPool i hi ((hpk _ h).poolMem hT)⟩
  · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
    rw [parkerOf_congr hi harr]
    exact hpp.lowPool _ ⟨hT, .inr (.inr ⟨i, hi, ho0, inRange_add (by decide) hj⟩)⟩
  · have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
    rw [parkerOf_congr hi harr]
    exact hl.kept _ (PoolAt.parkerMapped hT hpool hi ho0 j hj)

end

/-! ## `drain`'s call -/

section
variable [Host]

/-- **`drain`'s call** (`D.site`): past the wake loop `W`, `drain(p)`, its precondition met for
the job of `n` tasks published with the vtable `vt` and the trampoline `tr`. -/
theorem pub_call {k : Nat} (hp : Placed Execute.SegmentsRun.code k) (W : WakeCode) (D : DrainCode)
    (hWD : W.done = D.site) {vt tr : Label} {lo : Nat} (hlo : lo + 8 ≤ 2448) {rt : Runtime}
    {S Sw Sd : Nat} {R it cell p wp : BitVec 64} {T w0 n : Nat} {σ : RtState} {d : DataMem}
    (hy : PHyp vt tr rt S Sw Sd R it cell T w0 σ d) (hpp : PPool vt S R it cell p wp T σ d)
    (hT : 2 ≤ T) {m1 : MachineData} (hl : LockOut lo vt R p wp T n d m1) {st : MachineState}
    (h : WDone k W R p wp T Sw m1.dmem st) :
    Eventually (step1 Host.exe)
      (DCall k Sd D.ret lo ⟨R + 704#64, vtA vt, n, Kraken.label! tr⟩ rt σ R cell p wp T w0 Sw d) st := by
  obtain ⟨harr, hc⟩ := wctx_of (Sw := Sw) hlo hy hpp hT hl
  obtain ⟨hpc, hrsp, hdf, hrbp, hr13, hwk⟩ := h
  have hF := hy.frame
  have hpre := hpp.pre
  have hpool := hpre.pool
  have hpb := PoolAt.bytes hpool
  have h80 : ∀ q, InRange (R + BitVec.ofNat 64 lo) 8 q → stk R S q := fun q hq ↦
    hF.win_stk (lo := lo) hlo (by decide) hq
  have hst : ∀ q, wakeSt R Sw q → stk R S q := fun q hq ↦ wakeSt_stk hF hy.sw hq
  have hPlow : ∀ q, InRange p poolBytes q → ¬ stk R S q := fun q hq ↦ hpp.lowPool q ⟨hT, .inl hq⟩
  have hpk : ∀ q, Parkers wp T m1.dmem q → Parkers wp T d q := fun q ⟨i, hi, ho, hin⟩ ↦
    ⟨i, hi, once_congr hi (fun q hq ↦ (harr q hq).symm) ho, by rwa [parkerOf_congr hi harr] at hin⟩
  set d2 := st.data.dmem
  let env : Env := Env.ofMachine st.data [(R - 8#64, 2456)] (fun _ ↦ 0) (Host.addrOf (k + D.ret)).toBitVec
  have hfm : Mapped d2 (R - 8#64) 2456 := fun i hi ↦ hwk.1 _ (hc.lowMapped _ (hF.frame_stk hi))
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, rsp8]
  obtain ⟨hs0, hdi0, hmem0, hk0⟩ := D.s0_S
  refine walk_then hp D.eq hwf.toWFRo ⟨rfl, trivial⟩ (hpc.trans (by rw [hWD])) hm0 ⟨?_, trivial⟩
  rintro ⟨d3, pc3⟩ ⟨hm', -, hpc3, hret3⟩
  have hwin : ∀ w ∈ D.s0.mem, w.r = 0 → w.off + w.n ≤ 8 := by rw [hmem0]; decide
  -- The call's push wrote the return slot only.
  have h23 : ∀ q, ¬ wakeSt R Sw q → d3.dmem.get? q = d2.get? q := fun q hq ↦
    frame_same hm' hwf.toWFRo rfl (rs := []) D.writes (P := fun i ↦ i < 8)
      (fun i _ hP ↦ findWrite_none fun w hw hr ↦ by have := hwin w hw hr; omega)
      (fun _ hP ↦ hq (ret_wakeSt hF hy.sw hP)) (fun r hr ↦ by cases hr)
  have hkeep : ∀ q, ¬ pubW lo R Sw p wp T d q → d3.dmem.get? q = d.get? q := fun q hq ↦ by
    simp only [pubW, not_or] at hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    rw [h23 q h4, hwk.2 q fun h ↦ h.elim (fun h ↦ h3 (hpk q h)) h4]
    exact hl.same q fun h ↦ h.elim h1 h2
  have hk03 : Kept d d3.dmem := fun q hq ↦ hm'.kept hwf q (hwk.1 q (hl.kept q hq))
  -- What the publication writes is the stack's or the pool's.
  have hW : ∀ q, pubW lo R Sw p wp T d q → stk R S q ∨ PoolMem p wp T d q := by
    intro q hq
    rcases hq with h | h | h | h
    · exact .inl (h80 q h)
    · exact .inr ⟨hT, .inl h⟩
    · exact .inr (h.poolMem hT)
    · exact .inl (hst q h)
  have nW : ∀ q, ¬ stk R S q → ¬ PoolMem p wp T d q → ¬ pubW lo R Sw p wp T d q :=
    fun q h1 h2 hq ↦ (hW q hq).elim h1 h2
  have nWstat : ∀ q, Statics q → ¬ pubW lo R Sw p wp T d q := fun q hq ↦
    nW q (hy.statLow q hq) fun hm ↦ hpre.not_statics hm hq
  have hrspm : rspOf d3 = R - 8#64 := (hm'.regs .rsp (.ptr 0 0) hs0).trans (add_ofInt_zero _)
  have hrdi : reg d3 .rdi = p := (hm'.regs .rdi _ hdi0).trans hrbp
  -- The pool's bytes are `m1`'s.
  have hP13 : ∀ q, InRange p poolBytes q → d3.dmem.get? q = m1.dmem.get? q := fun q hq ↦ by
    rw [h23 q fun h ↦ hPlow q hq (hst q h)]
    exact hwk.pool hc.wake (fun q hs hq' ↦ hPlow q hq' (hst q hs)) q hq
  have hPw : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt m1.dmem (p + BitVec.ofNat 64 o) n v →
      WordAt d3.dmem (p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦
    hP13 _ (by rw [add_ofNat_add_ofNat]; exact inRange_add (by decide) (by omega))
  have hfb := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have hal := hy.align
  have hsd := hy.sd
  refine .done _ ⟨hpc3, hret3, hrspm, hrdi,
    (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk0 (r := .r13) (by simp)).trans hr13,
    (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk0 (r := .rbp) (by simp)).trans hrbp,
    JoinAt.of_lock hpool hk03 (fun i hi hP ↦ by
        rw [hP13 _ (inRange_add (by decide) hi)]; exact hl.poolKeep i hi hP)
      (fun i hi ↦ hkeep _ (nWstat _ (.inr (.inr (inRange_add (by decide) hi))))) hy.panicNw
      (hPw (by decide) hl.entry) (hPw (by decide) hl.exited) (hPw (by decide) hl.lock),
    ?_, ?_, ?_, hk03, hkeep,
    fun i hi hP ↦ (hP13 _ (inRange_add (by decide) hi)).trans (hl.poolKeep i hi hP), fun q hq ↦ ?_⟩
  · -- `drain`'s precondition.
    show DrainPre Sd T _ cell 0 w0 d3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hy.w0, hm'.df.trans hdf⟩
    · refine ⟨by rw [hrspm, hfb]; omega, by rw [hrspm, hfb]; omega, fun i hi ↦ ?_⟩
      rw [hrspm]
      exact hk03 _ (hy.lowOk _ (wakeSt_stk hF hsd (inRange_add (by omega) hi))).1
    · rw [hrspm, hfb]; omega
    · exact TopologyAt.of_agree hy.topo fun i hi ↦
        hkeep _ (nWstat _ (.inl (inRange_add (by decide) hi)))
    · rw [hrdi]; exact hpb.2
    · rw [hrdi]; exact hPw (by decide) hl.job.2.2.2
    · rw [hrdi]
      refine ⟨fun h0 ↦ ?_, hPw (by decide) hl.job.1, hPw (by decide) hl.job.2.1,
        hPw (by decide) hl.job.2.2.1,
        hy.vt.of_agree fun i hi ↦ hkeep _ (nW _ (hy.vtOff i hi).1 (hpp.vtPool i hi)), hy.vtNw⟩
      have := congrArg BitVec.toNat (show R + 704#64 = 0#64 from h0)
      rw [hF.off_toNat (o := 704) (by decide)] at this
      simp at this
    · exact hy.cellW.of_agree fun i hi ↦ hkeep _ (nW _ (hy.cellLow i hi) (hpre.cellApart i hi))
  · exact RtAt.of_same hy.rt hk03 hkeep
      (fun q hq ↦ (hW q hq).elim (fun h ↦ (hy.lowOk q h).2) (hpre.own q))
      (fun l hl' i hi hq ↦ (hW _ hq).elim (fun h ↦ hy.got l hl' i hi h) (hpre.got l hl' i hi))
  · refine hl.lockAddr.of_agree fun i hi ↦ ?_
    have e : R + BitVec.ofNat 64 lo + BitVec.ofNat 64 i = R + BitVec.ofNat 64 (lo + i) :=
      add_ofNat_add_ofNat _ _ _
    have hnw : ¬ wakeSt R Sw (R + BitVec.ofNat 64 lo + BitVec.ofNat 64 i) := by
      rw [e]; exact not_wakeSt_off hF hy.sw (by omega)
    have hs : stk R S (R + BitVec.ofNat 64 lo + BitVec.ofNat 64 i) := h80 _ (inRange_add (by decide) hi)
    rw [h23 _ hnw]
    exact hwk.2 _ fun h ↦ h.elim (fun h ↦ hpp.lowPool _ ((hpk _ h).poolMem hT) hs) hnw
  · have hns : ¬ wakeSt R Sw q := fun h ↦ hpp.lowPool q ⟨hT, .inr (.inl hq)⟩ (hst q h)
    rw [h23 q hns, hwk.array hc.wake (fun q h hin ↦ hc.arrLow q hin (hst q h)) q hq]
    exact harr q hq

/-! ## The inline path -/

/-- **The inline path** (`L606`, `3839`), R14 `a` (the last index, `L + w - 1`) and R15 `w` (the
width): with `a < w` (no chunks), on to `L608` (`3849`); else the trampoline called on `[0, RBX)`. -/
theorem pub_inline {k : Nat} (hp : Placed Execute.SegmentsRun.code k) {S : Nat} {R : BitVec 64}
    (hF : FrameFit S R) {a w : Nat} (ha : a < 2 ^ 64) (hw : w < 2 ^ 64) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3839)) (hrsp : reg st.data .rsp = R) (hdf : st.data.df = false)
    (hfm : Mapped st.data.dmem (R - 8#64) 2456) (hr14 : reg st.data .r14 = BitVec.ofNat 64 a)
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 w) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 3849) ∧ a < w ∧ st'.data.dmem = st.data.dmem ∧
        reg st'.data .rsp = R ∧ st'.data.df = false ∧
        ∀ v, WordAt st.data.dmem (R + 64#64) 8 v → reg st'.data .rax = BitVec.ofNat 64 v) ∨
      (st'.pc = Kraken.label! finishFixupsTrampoline ∧ w ≤ a ∧ retOf st'.data = Host.addrOf (k + 3847) ∧
        reg st'.data .rsp = R - 8#64 ∧ reg st'.data .rdi = R + 704#64 ∧ reg st'.data .rsi = 0#64 ∧
        reg st'.data .rdx = reg st.data .rbx ∧ st'.data.df = false ∧ Kept st.data.dmem st'.data.dmem ∧
        SameOutside st.data.dmem st'.data.dmem (InRange (R - 8#64) 8))) st := by
  let env : Env := Env.ofMachine st.data [(R - 8#64, 2456)] (fun _ ↦ 0) (Host.addrOf (k + 3847)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, rsp8]
  have c_empty : cEmpty.eval env = decide (a < w) := by
    show ((!CmpOp.apply .ult .W64 (reg st.data .r15) (reg st.data .r14)) &&
      !CmpOp.apply .eq .W64 (reg st.data .r15) (reg st.data .r14)) = _
    rw [hr14, hr15, ult_apply hw ha, eq_apply hw ha]
    by_cases h1 : w < a <;> by_cases h2 : w = a <;> simp [h1, h2] <;> omega
  obtain ⟨hs0, hax0, hmem0, -, hs1, hdi1, hsi1, hdx1, hmem1, -⟩ := pI_S
  refine walk_then hp pI_eq hwf.toWFRo ⟨trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d', pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_empty] at hc1
    refine .done _ (.inl ⟨hpc', of_decide_eq_true hc1, hm'.dmem_eq hwf hmem0,
      (hm'.regs .rsp _ hs0).trans (rsp8 R), hm'.df.trans hdf, fun v hv ↦ (hm'.regs .rax _ hax0).trans ?_⟩)
    refine ProverX64V3Clmul.Pool.Fixups.load_eval ?_
    show WordAt st.data.dmem (R - 8#64 + BitVec.ofNat 64 (64 + 8)) 8 v
    rw [frame_addr]; exact hv
  · rintro ⟨d', pc⟩ ⟨hm', ⟨hc1, -⟩, hpc', hret'⟩
    rw [c_empty] at hc1
    have hwin : ∀ w ∈ pI.S1.mem, w.r = 0 → w.off + w.n ≤ 8 := by rw [hmem1]; decide
    refine .done _ (.inr ⟨hpc', by have := of_decide_eq_false hc1; omega, hret',
      (hm'.regs .rsp _ hs1).trans (add_ofInt_zero _), (hm'.regs .rdi _ hdi1).trans ?_,
      hm'.regs .rsi _ hsi1, hm'.regs .rdx _ hdx1, hm'.df.trans hdf, hm'.kept hwf, fun q hq ↦ ?_⟩)
    · show R - 8#64 + BitVec.ofInt 64 712 = R + 704#64
      rw [show BitVec.ofInt 64 712 = BitVec.ofNat 64 (704 + 8) from rfl, frame_addr]
    · exact frame_same hm' hwf.toWFRo rfl (rs := []) pI_W (P := fun i ↦ i < 8)
        (fun i _ hP ↦ findWrite_none fun w hw hr ↦ by have := hwin w hw hr; omega)
        (fun _ hP ↦ hq hP) (fun r hr ↦ by cases hr)

/-! ## The publication -/

/-- **The fixups' job published** (`L583`, `3728`), the task count `⌈L / w⌉` in RBX, R14 `L + w - 1`,
R15 `w`: with two tasks and two threads or more, the job in the pool, the workers woken, and
`drain(p)` called with its precondition (`DCall`); else the inline path (`PInline`). -/
theorem pub_spec {k : Nat} (hp : Placed Execute.SegmentsRun.code k) {rt : Runtime} {S Sw Sd : Nat}
    {R it cell : BitVec 64} {T w0 : Nat} {σ : RtState} {d : DataMem}
    (hy : PHyp fixVt finishFixupsTrampoline rt S Sw Sd R it cell T w0 σ d)
    {Q : BitVec 64 → BitVec 64 → Prop}
    (hpool : 2 ≤ T → ∃ p wp, PPool fixVt S R it cell p wp T σ d ∧ Q p wp) (hwake : FutexWakeSpec Sw)
    {w L : Nat} (hw : 0 < w) (hw64 : w < 2 ^ 64) (hLw : L + w - 1 < 2 ^ 64) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3728)) (hrsp : reg st.data .rsp = R) (hdf : st.data.df = false)
    (hd : st.data.dmem = d) (hrbx : reg st.data .rbx = BitVec.ofNat 64 ((L + w - 1) / w))
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (L + w - 1)) (hr15 : reg st.data .r15 = BitVec.ofNat 64 w) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ p wp, Q p wp ∧ DCall k Sd 3776 80 (finishFixupsJob (R + 704#64) fixVtA w L) rt σ R cell p wp
        T w0 Sw d st') ∨
      (((L + w - 1) / w < 2 ∨ T < 2) ∧ PInline k R ((L + w - 1) / w) L d st')) st := by
  have hF := hy.frame
  have hn : (L + w - 1) / w < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hLw
  have hfm : Mapped d (R - 8#64) 2456 := fun i hi ↦ (hy.lowOk _ (hF.frame_stk hi)).1
  have hTap : Apart (R - 8#64) 2456 (addrOf topologyLabel) topoBytes :=
    hF.apart (by decide) fun i hi ↦ hy.statLow _ (.inl (inRange_add (by decide) hi))
  subst hd
  refine Eventually.bind (pub_head hp hF hpc hrsp hrbx hn hfm hy.topo hy.topoNw hTap hy.tlt)
    fun st1 ⟨h1, hd1, hrsp1, hdf1, hk1⟩ ↦ ?_
  rcases h1 with ⟨hpc1, hn2, hT2⟩ | ⟨hpc1, hlt⟩
  · obtain ⟨p, wp, hpp, hQ⟩ := hpool hT2
    refine Eventually.bind (pub_lock hp fixLock hy hpp hT2 hn hpc1 hrsp1 (hdf1.trans hdf) hd1
      (fun _ _ ↦ (hk1 .rbx (by simp [pubKeep])).trans hrbx)) fun st2 ⟨hpc2, hl⟩ ↦ ?_
    obtain ⟨-, hc⟩ := wctx_of (Sw := Sw) fixLock.lo_lt hy hpp hT2 hl
    have hpm : Mapped st2.data.dmem p poolBytes ∧ NoWrap p poolBytes :=
      ⟨fun i hi ↦ hl.kept _ ((PoolAt.bytes hpp.pre.pool).1 i hi), (PoolAt.bytes hpp.pre.pool).2⟩
    refine Eventually.bind (wake0 hp fixWake hT2 hpc2 hl hc hpm) fun st3 h3 ↦ ?_
    refine Eventually.bind (wake_loop hp fixWake hc hwake _ 0 rfl st3 h3) fun st4 h4 ↦ ?_
    exact Eventually.mono (pub_call hp fixWake fixDrain rfl fixLock.lo_lt hy hpp hT2 hl h4)
      fun st5 h5 ↦ .inl ⟨p, wp, hQ, h5⟩
  · refine Eventually.mono (pub_inline hp hF hLw hw64 hpc1 hrsp1 (hdf1.trans hdf) (hd1 ▸ hfm)
      ((hk1 .r14 (by simp [pubKeep])).trans hr14) ((hk1 .r15 (by simp [pubKeep])).trans hr15))
      fun st' h' ↦ .inr ⟨hlt, ?_⟩
    rcases h' with ⟨hpc', hlt', hd', hrsp', hdf', hax'⟩ | ⟨hpc', hle', hret', hrsp', hrdi', hrsi', hrdx', hdf', hk', hs'⟩
    · exact .inl ⟨hpc', by omega, hd'.trans hd1, hrsp', hdf', fun v hv ↦ hax' v (by rw [hd1]; exact hv)⟩
    · exact .inr ⟨hpc', by omega, hret', hrsp', hrdi', hrsi',
        hrdx'.trans ((hk1 .rbx (by simp [pubKeep])).trans hrbx), hdf', hd1 ▸ hk', hd1 ▸ hs'⟩

end

end

end ProverX64V3Clmul.Pool.FinishCall
