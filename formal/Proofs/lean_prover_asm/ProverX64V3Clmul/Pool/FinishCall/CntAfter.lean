module

public import ProverX64V3Clmul.Pool.FinishCall.After
public import ProverX64V3Clmul.Pool.FinishCall.CntDrain

/-!
# The count pass's dispatch in `segments::run`, from `drain`'s return to `L731` (x86-64)

`counts_join`: from `drain`'s call for the count pass's job (`CntDrain`), with `drain` returned as
`finishCounts_site_env` states (`FinishCountsPost`), the join (`join_tail hp cntJoin`) takes the
machine to `L731` (`4567`), RAX `IN_TASK`'s address, the `Pool` between two dispatches again
(`PoolAt`), memory as `drain` left it but in the `Pool`. As `fixups_join`, at the count pass's
directives.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun

public section

section
variable [Host]

/-- **From `drain`'s return to `L731`** for the count pass's job: the join, the `Pool` between two
dispatches again. -/
theorem counts_join {k : Nat} (hp : Placed Execute.SegmentsRun.code k) {rt : Runtime}
    {S Sw Sd Sa : Nat} {R it cell base rs tot : BitVec 64} {seg : Nat → BitVec 64} {L P T w0 : Nat}
    {σ σ' : RtState} {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {d : DataMem} (h : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d)
    {b p wp : BitVec 64} {d0 : DataMem} {st : MachineState}
    (hc : CntDrain k S Sd rt σ' R it cell b tot seg L P T w0 tbs off lines p wp d0 st) (hT : 2 ≤ T)
    {m' : MachineData} (hpost : FinishCountsPost tot seg L P Sd σ' T lines st.data m')
    (hrsp' : rspOf m' = rspOf st.data + 8#64) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 4567) ∧ reg st'.data .rsp = R ∧
      reg st'.data .rax = it ∧ st'.data.df = false ∧ Kept m'.dmem st'.data.dmem ∧
      SameOutside m'.dmem st'.data.dmem (InRange p poolBytes) ∧ PoolAt p wp T st'.data.dmem)
      ⟨m', Host.addrOf (k + 4007)⟩ := by
  obtain ⟨hbytes, ⟨hsv, hkm⟩, hdf'⟩ := hpost
  have hF := h.frame
  have hpp := hc.pp
  have hpre := hpp.pre
  have hpool := hpre.pool
  have hpb := PoolAt.bytes hpool
  set m := st.data with hm
  have hrspm : rspOf m = R - 8#64 := hc.rsp
  have hsw : Sd + drainFrame ≤ S := h.sd
  have hk0 := hc.kept
  -- `drain` keeps a byte off its frame and no count's.
  have keep : ∀ q, OffRt σ' T tbs off lines q → (m.dmem.get? q).isSome → ¬ stk R S q →
      ¬ InRange p poolBytes q → (∀ j < P, ¬ slotReg tot seg L j q) →
      m'.dmem.get? q = m.dmem.get? q :=
    fun q hoff hmap hns hnp hcnt ↦ (hbytes q (not_drainFrame hrspm hc.rdi hoff hmap
      (fun hw ↦ hns (wakeSt_stk hF hsw hw)) fun hc ↦ hnp (counter_pool hc))).2 hcnt
  -- A pool byte at an offset outside the counter.
  have keepP : ∀ i < poolBytes, (i < 128 ∨ 136 ≤ i) →
      m'.dmem.get? (p + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi hic ↦ by
    have hpm : PoolMem p wp T d0 (p + BitVec.ofNat 64 i) := ⟨hT, .inl (inRange_add (by decide) hi)⟩
    exact (hbytes _ (not_drainFrame hrspm hc.rdi (hc.ppOff _ hpm) (hk0 _ (hpb.1 i hi))
      (fun hw ↦ hpp.lowPool _ hpm (wakeSt_stk hF hsw hw)) (not_counter hpb.2 hi hic))).2
      (hc.ppCnt _ hpm)
  -- A frame byte off the scratch stack.
  have keepF : ∀ {o : Nat}, o < 2448 →
      m'.dmem.get? (R + BitVec.ofNat 64 o) = m.dmem.get? (R + BitVec.ofNat 64 o) := fun {o} ho ↦ by
    have hs : stk R S (R + BitVec.ofNat 64 o) := hF.win_stk (lo := o) (n := 1) (by omega) (by decide)
      (by have := inRange_add (a := R + BitVec.ofNat 64 o) (n := 1) (i := 0) (by decide) (by decide)
          rwa [BitVec.add_zero] at this)
    refine (hbytes _ (not_drainFrame hrspm hc.rdi (hc.stkOff _ hs).1 (hk0 _ (hc.stkOff _ hs).2)
      (not_wakeSt_off hF hsw ho) fun hc' ↦ hpp.lowPool _ ⟨hT, .inl (counter_pool hc')⟩ hs)).2
      (h.frameCnt _ hs)
  have keepS : ∀ q, Statics q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    keep q (hc.statOff q hq) (hk0 q (statics_mapped hc.topo hpool hq)) (h.statLow q hq)
      (fun hp' ↦ hpre.not_statics ⟨hT, .inl hp'⟩ hq) (h.statCnt q hq)
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_add (by decide) hi))
  -- The join's facts at `drain`'s return.
  have hjoin' : JoinAt p m'.dmem := hc.join.of_agree hkm
    (fun i hi1 hi2 ↦ keepP i hi2 (by unfold poolEntry at hi1; omega))
    (fun i hi ↦ keepS _ (hGS i hi))
  have hwA : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt m.dmem (R + BitVec.ofNat 64 o) 8 v →
      WordAt m'.dmem (R + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]; exact keepF (by omega)
  have hfm : Mapped m'.dmem (R - 8#64) 2456 := fun i hi ↦
    hkm _ (hk0 _ (hc.stkOff _ (hF.frame_stk hi)).2)
  have hPapart : Apart (R - 8#64) 2456 p poolBytes :=
    hF.apart (by decide) fun i hi ↦ hpp.lowPool _ ⟨hT, .inl (inRange_add (by decide) hi)⟩
  have hGapart : Apart (R - 8#64) 2456 (addrOf globalPanicCountLabel) 8 :=
    hF.apart (by decide) fun i hi ↦ h.statLow _ (hGS i hi)
  have hPG : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hpre.not_statics ⟨hT, .inl hin⟩ (hGS i hi)
  have hsave : ∀ r, calleeSaved r = true → reg m' r = reg m r := hsv
  have hrspR : reg m' .rsp = R := by
    show rspOf m' = R
    rw [hrsp', hrspm, BitVec.sub_add_cancel]
  refine Eventually.mono (join_tail hp cntJoin hF hjoin' (hwA (o := 128) (by decide) hc.lock)
      (hwA (o := 64) (by decide) hc.itW) hfm hPapart hGapart hPG rfl hrspR
      ((hsave .rbp rfl).trans hc.rbp) ((hsave .r13 rfl).trans hc.r13) rfl)
    fun st' ⟨hpc', hrsp'', hrax', hdf'', hk', hs', hj', hl', hpl', hpay'⟩ ↦
      ⟨hpc', hrsp'', hrax', hdf''.trans hdf', hk', hs', ?_⟩
  -- The pool between two dispatches again, from the chain's.
  have hnoPool : ∀ q, ¬ InRange p poolBytes q → st'.data.dmem.get? q = m'.dmem.get? q := hs'
  refine PoolAt.of_join hpool (fun q hq ↦ hk' q (hkm q (hk0 q hq)))
    (fun i hi hP hJ ↦ (hj' i hi hJ).trans ((keepP i hi (by unfold PubOff at hP; omega)).trans
      (hc.poolKeep i hi hP))) (fun q hq ↦ ?_) (fun q hq ↦ ?_) hl' hpl' hpay'
  · have hpm : PoolMem p wp T d0 q := ⟨hT, .inr (.inl hq)⟩
    have hnp : ¬ InRange p poolBytes q := not_inRange_of_apart hpre.workers hpb.2 (PoolAt.array hpool).2 hq
    rw [hnoPool q hnp, keep q (hc.ppOff q hpm) (hk0 q (PoolAt.memMapped hpool hpm)) (hpp.lowPool q hpm)
      hnp (hc.ppCnt q hpm)]
    exact hc.arr q hq
  · have hnp : ¬ InRange p poolBytes q := fun hp' ↦ hpre.not_statics ⟨hT, .inl hp'⟩ hq
    rw [hnoPool q hnp, keepS q hq]
    exact hc.same q fun hc' ↦ hc'.elim (h.statLow q hq) fun hc' ↦ hc'.elim
      (fun hi ↦ h.itStatics (eq_of_inRange_one hi ▸ hq)) fun hc' ↦ hpre.not_statics hc' hq

end

end

end ProverX64V3Clmul.Pool.FinishCall
