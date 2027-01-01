module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsEnd

/-!
# `Witness::prove`'s sums dispatch: the pool's path (x86-64)

- `JobByte`: what a byte of the job is at the head (none of the dispatch's shared bytes, of the runtime's or of its GOT slots, data memory);
- `SumsHead.inv`: the job's invariant at the head; `SumsHead.view`: in the sequential view of `drain`'s call;
- `sums_pool`: from `POOL`'s test to the dispatch's end (`SumsEnd`), by `AtOpen.sums` from the opening to the end of the wait.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At KAt)
open ProverX64V3Clmul.KeccakGkr.StepSums (Layout JobEnv Inv Reads RdG Bytes)

@[expose] public section

/-- **A byte of the job at the head**, in memory `d` with the lines `lines`, the runtime `σc`: none of the dispatch's shared bytes, none of the
runtime's memory or its GOT slots, data memory, off what the dispatch's own code writes; on the call's stack only in the frame from `104`. -/
structure JobByte [Host] (c : Call) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (d : MachineData) (q : BitVec 64) : Prop where
  shared : ¬ c.X.Shared lines d.dmem q
  own : ¬ σc.own q
  map : (d.dmem.get? q).isSome
  got : GotApart q 1
  disp : ¬ (DispW kitK2 c d q ∨ (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines d.dmem q)
  stack : scratchRet c.m0 c.n q → c.base.toNat + 104 ≤ q.toNat

end

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {tns : List (BitVec 64 × BitVec 64)} {sps : List (BitVec 64)} {d : MachineData}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState}

/-- A byte of a block of the run. -/
theorem jobByte_block (he : Entry c) {bl : List Region} (hr : RunAt c lines bl (sp1 c) σc d) {b : Region} (hb : b ∈ bl) {q : BitVec 64}
    (hin : InRange b.1 b.2 q) : JobByte c lines σc d q := by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  obtain ⟨ho, hm⟩ := hr.block_off hb hin
  have hns := he.block_not_stack hr hb hin
  have hS := (hr.blOff b hb q hin).1
  refine ⟨hS, ho, hm, gotApart_one (hr.frame.rtAt.2.2.2.1 b (hr.blocks b hb).1) hin, off_disp hr hS ho hm
    (fun h ↦ hns (frame_scratch he (by unfold InRange at h ⊢; omega))) (fun h ↦ hns (frame_scratch he (by
      obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
      rw [e, add_add_ofNat]
      exact inRange_of_lt _ (by omega)))) fun h ↦ hns (he.out_stack h).1, fun h ↦ absurd h hns⟩

/-- A byte that the job reads. -/
theorem jobByte_src (he : Entry c) {bl : List Region} (hr : RunAt c lines bl (sp1 c) σc d) {q : BitVec 64} (hq : JobSrc c bl q) :
    JobByte c lines σc d q := by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  rcases hq with ⟨h1, h2, h3⟩ | ⟨b, hb, hin⟩ | hR
  · have hst : scratchRet c.m0 c.n q := frame_scratch he (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
    have hS := hr.stackX q (.inl hst)
    have ho : ¬ σc.own q := KeccakGkr.Frame.not_own he.rt hr.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst
    have hm := hr.stackMapped he hst
    have hv : (c.base + BitVec.ofNat 64 312).toNat = c.base.toNat + 312 := toNat_add_ofNat _ _ (by omega)
    refine ⟨hS, ho, hm, fun l hl i hi hin ↦ he.rt.2.2.2.2.2 l hl i hi ?_, off_disp hr hS ho hm
      (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega) (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv]; omega)
      (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega), fun _ ↦ h1⟩
    rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]
    exact hst
  · exact jobByte_block he hr hb hin
  · have hm0 := he.rdMap q hR
    have hS := hr.rd_notShared he hR hm0
    have hns := (he.rd q hR).2.1
    have ho : ¬ σc.own q := fun h ↦ (rel_of_born (hr.born (.inl h))).elim (he.rd_not_rel hR) (not_unm_of_isSome hm0)
    have hm : (d.dmem.get? q).isSome := by rw [hr.rd_get he hR hm0]; exact hm0
    refine ⟨hS, ho, hm, (he.rdX q hR).2, off_disp hr hS ho hm
      (fun h ↦ hns (frame_scratch he (by unfold InRange at h ⊢; omega))) (fun h ↦ hns (frame_scratch he (by
        obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
        rw [e, add_add_ofNat]
        exact inRange_of_lt _ (by omega)))) fun h ↦ hns (he.out_stack h).1, fun h ↦ absurd h hns⟩

/-- The buffer's bytes: `48 n` from ghost `82`. -/
theorem layM_buf {q : BitVec 64} : InRange (layM c g tns sps).buf (24 * (layM c g tns sps).N) q ↔ InRange (g 82) (48 * nM c) q := by
  rw [show 24 * (layM c g tns sps).N = 48 * nM c by show 24 * (2 * nM c) = _; omega]
  exact Iff.rfl

/-- **Every byte of the job** at the head. -/
theorem SumsHead.byte (H : SumsHead c g tns sps d) (he : Entry c) (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc d) {q : BitVec 64}
    (hq : Bytes (layM c g tns sps) q) : JobByte c lines σc d q := by
  rcases hq with hq | hq
  · exact jobByte_src he hr ((H.src q hq).imp_right (·.imp_left fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩))
  · exact jobByte_block he hr (b := sumsBl c g) List.mem_cons_self (layM_buf.mp hq)

/-- **The job's invariant at the head.** -/
theorem SumsHead.inv (H : SumsHead c g tns sps d) (he : Entry c) (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc d) :
    Inv (layM c g tns sps) d.dmem := by
  have hnw := hr.blockNw (b := sumsBl c g) List.mem_cons_self
  refine ⟨H.env, fun q hq ↦ (H.byte he hr hq).map, ?_, fun q hq hR ↦ ?_⟩
  · rw [show 24 * (layM c g tns sps).N = 48 * nM c by show 24 * (2 * nM c) = _; omega]
    exact hnw
  have hq := layM_buf.mp hq
  have hns := he.block_not_stack hr (b := sumsBl c g) List.mem_cons_self hq
  rcases hR with hR | hR
  · obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
    rcases H.src q hR with ⟨h1, h2, -⟩ | ⟨b, hb, hin⟩ | hR
    · exact hns (frame_scratch he (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega))
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp H.run.2.2).1 b hb) hnw (hr.blockNw (List.mem_cons_of_mem _ hb)) hin hq
    · exact (hr.rdByte he hR (he.rdMap q hR)).2 _ List.mem_cons_self hq
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hR
    exact hr.frame.rtAt.2.2.2.1 _ (hr.blocks _ List.mem_cons_self).1 "memset" (by simp [runtimeSyms]) j hj hq

/-- **What the publication leaves of the job's memory**: each byte of the job as at the head, and `memset`'s GOT slot. -/
theorem pub_job (hI : ProverX64V3Clmul.DispKit.HeadInv kitK2.kit c σc lines d) {sl : List (Nat × Nat × DVal)} {d' : DataMem}
    (hk : ProverX64V3Clmul.DispKit.PubKeep kitK2.kit c sl d d') {q : BitVec 64}
    (hq : JobByte c lines σc d q ∨ InRange (gotAddr "memset") 8 q) : d'.get? q = d.dmem.get? q := by
  rcases hq with hq | hq
  · by_cases hin : InRange c.base 2016 q
    · exact hk.frame q (fun h ↦ hq.disp (.inl h)) hin
    · refine hk.same q fun h ↦ hq.disp (.inl ?_)
      rcases h with h | h | h | h
      · exact .inl h
      · exact absurd h hin
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
  · refine hk.same q fun h ↦ ?_
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact (ProverX64V3Clmul.DispKit.pub_offRt hI h).2 "memset" (by simp [runtimeSyms]) j hj (ProverX64V3Clmul.Mle.FillTab.inRange_self _)

/-- The claims of the sums' job write only the buffer. -/
theorem sums_eff {y : Layout} {d1 : DataMem} (hI : Inv y d1) {cell : BitVec 64} (hcell : ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cell + BitVec.ofNat 64 i))
    (cl : Claim) (d2 : DataMem) : SameOutside d2 (y.eff cl d2) (InRange y.buf (24 * y.N)) := fun q hq ↦
  (regions_confinedR (R := fun _ _ ↦ False) (y.taskRegions hI.bufN hcell y.tasks) fun _ _ _ h ↦ h).1 cl d2 q fun h ↦ hq (y.regionsW_buf h)

/-- The site's vtable. -/
theorem sumsVt_kit (he : Entry c) : ProveVt c.Rd c.m0.dmem kitK2.vt kitK2.tramp := he.vtS

/-- **The head** (`c1018`) as the kit's, with `n / 512` tasks. -/
theorem sumsHeadK {st0 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0 (rtRel (RelC c)))
    {bl : List Region} (hr : RunAt c lines bl (sp1 c) σc st0.data) :
    AtHead kitK2 k c c1018 (P1018 c) g st0 (fun _ ↦ False) lines bl σc (nM c / 512) st0 := by
  have hb0 : (c1018.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 hA rfl
  have hP := hA.p.p.1.p
  have hdf : st0.data.df = false := hP.k.df
  have h13 : reg st0.data .r13 = g 112 := hA.m.regs .r13 (.var 112) rfl
  have hbx : reg st0.data .rbx = g 125 := hA.m.regs .rbx (.var 125) rfl
  have hsp : rspOf st0.data = c.base + 16#64 := (hA.m.regs .rsp (.ptr 0 16) rfl).trans (by
    show (c1018.envAt k g st0.data).base 0 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq hb0]; rfl)
  have hbp : reg st0.data .rbp = g 105 := hA.m.regs .rbp (.var 105) rfl
  have h16 := At2.wordAt0 hA hb0 (o := 16) (v := .var 105) (by decide)
  refine ⟨hA.pc, hsp, h13.trans hP.tls.1, hbx.trans hA.p.tasks, lt_of_le_of_lt (Nat.div_le_self _ _) (by have := hP; exact lt_of_le_of_lt hA.p.p.1.nle (by decide)),
    Away.of_at2 hA hr hdf, fun r hr' ↦ ?_, .inr ?_⟩
  · obtain rfl := List.mem_singleton.mp hr'
    show reg st0.data .rbp = BitVec.ofNat 64 (wordOf st0.data.dmem (c.base + BitVec.ofNat 64 16) 8)
    rw [h16.2, hbp]
    exact (toNat_ofNat_eq (g 105)).symm
  · have h48 := At2.wordAt0 hA hb0 (o := 48) (v := .var 112) (by decide)
    rw [show (Sym.var 112).eval (c1018.envAt k g st0.data) = c.X.it from hP.tls.1] at h48
    exact h48

/-- The job is the kit's. -/
theorem sums_job (he : Entry c) : StepSums.job (layM c g tns sps) = kitK2.kit.job c (nM c / 512) := by
  have h : (layM c g tns sps).tasks = nM c / 512 := (layM c g tns sps).tasks_eq he.shape.nLog_ge (Nat.two_pow_pos _)
  unfold StepSums.job
  rw [h]
  rfl

/-- The sequential view of `drain`'s call in the sums' site. -/
abbrev sumsView (k : Nat) (c : Call) (σc : RtState) (Sd : Nat) (o : MachineData) : MachineData :=
  StepSums.SiteProve.view k Sd c.X.T c.X.p c.X.wp (c.base + 16#64) σc.thr o

/-- **The pool's facts at the opening** of the sums' dispatch. -/
theorem sums_openFacts (he : Entry c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0 (rtRel (RelC c)))
    (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc st0.data) (hT : 2 ≤ c.X.T) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) {o : MachineState}
    (hcore : ProverX64V3Clmul.DispKit.AtCore kitK2.kit k c .r15 1059 (nM c / 512) st0.data o) :
    ProverX64V3Clmul.DispKit.OpenFacts kitK2.kit c σc lines (nM c / 512) Sd st0.data o.data (sumsView k c σc Sd o.data) := by
  have hh := sumsHeadK hA hr
  have hk := hh.kit he (sumsVt_kit he)
  have hI := hk.inv
  have HP := openPre_of (K := kitK2) he hr hT (sumsVt_kit he) hh.rsp
  have hdisp := hr.disp
  have PP := hdisp.pool hT
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hlt := nM_lt he
  have hF16 : (c.base + 16#64).toNat = c.base.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  let KO := StepSums.SiteProve.openCtx Sd c.X.T c.X.p c.X.wp (c.base + 16#64) σc.thr o.data
  have hvr := Open.viewRegs_get (K := KO) (fin := StepSums.SiteProve.openFin) o.data.regs
  have hF8 : c.base + 16#64 - 8#64 = c.base + 8#64 := by bv_omega
  generalize hmv : sumsView k c σc Sd o.data = m
  have hrsp : rspOf m = c.base + 8#64 := by rw [← hmv]; exact hvr.2.1.trans hF8
  have hrdi : reg m .rdi = c.X.p := by rw [← hmv]; exact hvr.1
  have hdfm : m.df = false := by
    rw [← hmv]; exact (Open.view_df (K := KO) (fin := StepSums.SiteProve.openFin) (ret := Host.addrOf (k + 1072)) (d := o.data)).trans hcore.df
  have hkm : Kept o.data.dmem m.dmem := by rw [← hmv]; exact fun q hq ↦ Open.view_kept hq
  have hsm : SameOutside o.data.dmem m.dmem fun q ↦ InRange c.base 16 q ∨ InRange c.X.p 8 q ∨ InRange (c.X.p + BitVec.ofNat 64 256) 8 q := by
    rw [← hmv]
    refine fun q hq ↦ Open.viewMem_off fun hs ↦ ?_
    rcases hs with ⟨_, ho, -⟩ | hs | hs | hs
    · exact absurd ho List.not_mem_nil
    · exact hq (.inr (.inr hs))
    · exact hq (.inr (.inl hs))
    · have hs : InRange (c.base + 16#64 - 8#64) 8 q := hs
      rw [hF8] at hs
      refine hq (.inl ?_)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ 8 (by omega)]; omega), toNat_add_ofNat _ 8 (by omega)] at hs
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega
  exact ProverX64V3Clmul.DispKit.openFacts hI HP hh.rsp hT kitD2.okSl kitD2.okData hSd hcore.mem hrsp hrdi hdfm hkm hsm

/-- **The job at the call**: its invariant, its buffer zero, its bytes as the contract asks (`SiteBytes`). -/
theorem sums_call (he : Entry c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0 (rtRel (RelC c))) (H : SumsHead c g tns sps st0.data)
    (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc st0.data) (hT : 2 ≤ c.X.T) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) {o m : MachineData}
    (OF : ProverX64V3Clmul.DispKit.OpenFacts kitK2.kit c σc lines (nM c / 512) Sd st0.data o m) :
    Inv (layM c g tns sps) m.dmem ∧ (∀ q, InRange (layM c g tns sps).buf (24 * (layM c g tns sps).N) q → m.dmem.get? q = some 0) ∧
      ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem, StepSums.SiteBytes (layM c g tns sps) (dispOf c.rt Sd c.X.T c.X.tbs c.X.off (kitK2.kit.job c (nM c / 512))
        c.X.cell σc lines 0 m slot (fun _ ↦ False) AtStop stk mem) := by
  have hh := sumsHeadK hA hr
  have hk := hh.kit he (sumsVt_kit he)
  have hI := hk.inv
  have HP := openPre_of (K := kitK2) he hr hT (sumsVt_kit he) hh.rsp
  have hdisp := hr.disp
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  let y := layM c g tns sps
  have hrsp : rspOf m = c.base + 8#64 := OF.rsp
  have hrdi : reg m .rdi = c.X.p := OF.rdi
  -- The job's memory at the call.
  have hinv0 := H.inv he hr
  have hbyte := fun {q} (hq : Bytes y q) ↦ H.byte he hr hq
  have hjm : ∀ {q}, (JobByte c lines σc st0.data q ∨ InRange (gotAddr "memset") 8 q) → m.dmem.get? q = st0.data.dmem.get? q := fun hq ↦
    pub_job hI OF.memV.keep hq
  have hinv : Inv y m.dmem := hinv0.congr (fun q hq ↦ hjm (hq.imp_left fun h ↦ hbyte (.inl h))) fun q hq ↦ OF.memV.keep.kept q (hbyte hq).map
  have hscJ : ∀ {q}, JobByte c lines σc st0.data q → ¬ scratch m (Sd + drainFrame) q := fun {q} hq hs ↦ by
    have hsR : scratchRet m (Sd + drainFrame) q := by unfold scratch at hs; unfold scratchRet; unfold InRange at hs ⊢; omega
    have h1 := hq.stack ((stk_iff he).mp (OF.scr q hsR))
    have h8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
    have hSd' : Sd + drainFrame ≤ c.base.toNat + 8 := by omega
    have e1 : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat = c.base.toNat + 8 - (Sd + drainFrame) := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
    unfold scratch at hs
    rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hs
    omega
  have hpb : ∀ {q}, JobByte c lines σc st0.data q → ¬ PoolBytes σc c.X.T c.X.p c.X.wp c.X.cell c.X.tbs st0.data.dmem q := fun hq hb ↦
    hq.shared (Disp.shared_iff.mpr (.inl (ProverX64V3Clmul.Mle.FillTab.poolBytes_fixed hdisp.thr hb)))
  have hoff : ∀ {q}, JobByte c lines σc st0.data q → OffRt σc c.X.T c.X.tbs c.X.off lines q := fun hq ↦
    ⟨hq.own, hq.got, fun i hi hs ↦ hq.shared (hs.elim (fun hs ↦ .inr (.inr (.inr (.inl ⟨i, hi, hs⟩)))) fun hs ↦ .inl (.inr (.inr ⟨i, hi, hs⟩)))⟩
  refine ⟨hinv, fun q hq ↦ ?_, ?_⟩
  · rw [hjm (.inl (hbyte (.inr hq)))]
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange (layM_buf.mp hq)
    exact H.zero j hj'
  · intro slot hsl stk mem
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · have hb := hbyte hq
      obtain ⟨f1, f2⟩ := free_byte (rt := c.rt) (S' := Sd) (job := kitK2.kit.job c (nM c / 512)) (c0 := 0) (stk := stk) (mem := mem) (slot := slot)
        (priv := fun _ ↦ False) (stop := AtStop) (sc := ⟨c.X.tbs, c.X.off, lines⟩) hT HP.E OF.sinceV hrdi (hpb hb) hb.got fun h ↦ h
      exact ⟨hscJ hb, f2, f1, hoff hb⟩
    · have hb := hbyte (.inr hq)
      have hq' := layM_buf.mp hq
      have hns := he.block_not_stack hr (b := sumsBl c g) List.mem_cons_self hq'
      refine free_write (rt := c.rt) (S' := Sd) (σ := σc) (sc := ⟨c.X.tbs, c.X.off, lines⟩) (md := m) (job := kitK2.kit.job c (nM c / 512))
        (lines := lines) (c0 := 0) (stk := stk) (mem := mem) (slot := slot) (priv := fun _ ↦ False) (stop := AtStop) (hpb hb) hb.got
        (fun hv ↦ ?_) (fun hs ↦ ?_) (hsl q) fun ht ↦ hb.shared (Disp.shared_of_ro hT ht)
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hv
        have hrd := he.vtS.2.2 (40 + i) (by omega)
        rw [← add_add_ofNat] at hrd
        exact (hr.rdByte he hrd (he.rdMap _ hrd)).2 _ List.mem_cons_self hq'
      · rw [hrsp] at hs
        refine hns (frame_scratch he ?_)
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ 8 (by omega)]; omega), toNat_add_ofNat _ 8 (by omega)] at hs
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
        omega

open ProverX64V3Clmul.KeccakGkr.StepSums.SiteProve (AtOpen) in
/-- **The sums' site at the opening** (`AtOpen`). -/
theorem sums_atOpen (he : Entry c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0 (rtRel (RelC c))) (H : SumsHead c g tns sps st0.data)
    (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc st0.data) (hT : 2 ≤ c.X.T) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hS : StepSums.stackRoom StepSums.L2 c.rt.budget Sd) {o : MachineState}
    (hcore : ProverX64V3Clmul.DispKit.AtCore kitK2.kit k c .r15 1059 (nM c / 512) st0.data o)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) :
    AtOpen k c.rt Sd c.X.T c.X.tbs c.X.off c.X.cell σc lines c.X.p c.X.wp (c.base + 16#64) (layM c g tns sps) o := by
  have hdisp := hr.disp
  have PP := hdisp.pool hT
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hlt := nM_lt he
  have hF16 : (c.base + 16#64).toNat = c.base.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have OF := sums_openFacts he hA hr hT hSd hcore
  obtain ⟨hinv, hzero, hbytes⟩ := sums_call he hA H hr hT hSd OF
  have hj := sums_job (g := g) (tns := tns) (sps := sps) he
  have htk : (layM c g tns sps).tasks = nM c / 512 := (layM c g tns sps).tasks_eq he.shape.nLog_ge (Nat.two_pow_pos _)
  have hT60 : c.X.T < 2 ^ 60 := by
    have hnw := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
    unfold NoWrap workerBytes at hnw
    omega
  have hbud : c.rt.budget ≤ Sd + drainFrame := by unfold StepSums.stackRoom at hS; omega
  exact {
    pc := hcore.pc
    rsp := hcore.rsp
    pool := hcore.pool
    df := hcore.df
    room := by rw [hF16]; omega
    budget := hbud
    shut := hshut
    rtO := OF.rtO
    live := OF.live
    array := OF.array
    poolN := ⟨(ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2, (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2, PP.workers⟩
    exited := OF.memO.exited
    cellEq := hdisp.cellE
    cells := hdisp.cellsGot
    tasks := by
      refine ⟨Nat.zero_le _, ?_⟩
      rw [htk]
      have : nM c / 512 ≤ nM c := Nat.div_le_self _ _
      omega
    pre := by rw [hj]; have := OF.pre; rwa [show (c : ProverX64V3Clmul.DispKit.DispCtx).X.w0 = 0 from hdisp.w0E] at this
    rtAt := OF.rtV
    tls := OF.tls
    loc := OF.loc
    there := by rw [hj]; exact OF.there
    stk := OF.stk
    top := OF.top
    bar := by rw [hj]; exact fun slot hsl stk mem ↦ OF.bar slot hsl AtStop stk mem
    inv := hinv
    bytes := by rw [hj]; exact hbytes
    zero := hzero }

open ProverX64V3Clmul.KeccakGkr.StepSums.SiteProve (AtOpen) in
/-- **The sums' dispatch on the pool's path**: from `POOL`'s test to the dispatch's end. -/
theorem sums_pool (hp : Placed WitnessProve.code k) (he : Entry c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0 (rtRel (RelC c))) (H : SumsHead c g tns sps st0.data)
    (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc st0.data) (hT : 2 ≤ c.X.T) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    {kT : Nat} (hpT : Placed OpenStepSumsClosure04.code kT) (hFP : StepSums.FoldsPlaced)
    (hd : ClaimDrains c.rt Sd c.X.cell c.X.off) (hS : StepSums.stackRoom StepSums.L2 c.rt.budget Sd) {st1 : MachineState}
    (h : ProverX64V3Clmul.DispKit.AtPool kitH2 k c (nM c / 512) st0.data st1) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ lines' σ', SumsEnd k c g tns sps st0 lines σc lines' σ' st) st1 := by
  have hh := sumsHeadK hA hr
  have hk := hh.kit he (sumsVt_kit he)
  have HP := openPre_of (K := kitK2) he hr hT (sumsVt_kit he) hh.rsp
  refine Eventually.bind (ProverX64V3Clmul.DispKit.open_step (H := kitH2) hp hk open2 open2_ok kitD2.okN kitD2.okSl h) fun o ⟨hcore, hshut⟩ ↦ ?_
  have OF := sums_openFacts he hA hr hT hSd hcore
  have AO := sums_atOpen he hA H hr hT hSd hS hcore hshut
  have hj := sums_job (g := g) (tns := tns) (sps := sps) he
  let y := layM c g tns sps
  have hinv0 := H.inv he hr
  have hbyte := fun {q} (hq : Bytes y q) ↦ H.byte he hr hq
  refine Eventually.bind (AO.sums hp hpT hFP hd hS rfl rfl) fun st2 ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ ↦ ?_
  obtain ⟨σ', lines', hend⟩ := p6
  rw [hj] at hend
  have hBf : ∀ q, InRange (g 82) (48 * nM c) q → ∃ b ∈ sumsBl c g :: blkF c g tns, InRange b.1 b.2 q := fun q hq ↦ ⟨sumsBl c g, List.mem_cons_self, hq⟩
  have hcell : ∀ i < 8, ¬ InRange y.buf (24 * y.N) (c.X.cell + BitVec.ofNat 64 i) := fun i hi hin ↦
    (hbyte (.inr hin)).shared (.inr (.inl (.inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)))))
  have heff : ∀ cl d, SameOutside d (y.eff cl d) (InRange (g 82) (48 * nM c)) := fun cl d q hq ↦
    sums_eff hinv0 hcell cl d q fun h ↦ hq (layM_buf.mp h)
  refine (ProverX64V3Clmul.DispKit.after_wait hp hk HP hT kitD2.okSl (kr := []) (lockO := 312) kitD2.okIt rfl rfl (fun _ ↦ by decide) kitD2.wU kitD2.okU hSd
    (bf_kit he hh hBf) heff OF hend p5 p7 p1 p2 p3 p4 (fun x v hx ↦ by simp [ProverX64V3Clmul.DispKit.knDrain] at hx)).mono fun st' E ↦ ⟨lines', σ', ?_⟩
  have h105 : reg st'.data .rbp = g 105 := by
    have h1 := E.regs (.rbp, .word 16) (by exact List.mem_singleton_self _)
    have hb0 : (c1018.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 hA rfl
    have h16 := At2.wordAt0 hA hb0 (o := 16) (v := .var 105) (by decide)
    refine h1.trans ?_
    show BitVec.ofNat 64 (wordOf st0.data.dmem (c.base + BitVec.ofNat 64 16) 8) = _
    rw [h16.2]
    exact toNat_ofNat_eq (g 105)
  refine ⟨E.pc, E.rsp, h105, E.kept, fun q hq ↦ E.same q fun hx ↦ hq ?_, ?_, p8, fun e hee ↦ ?_⟩
  · rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl ⟨hT, hx⟩))
    · exact .inr (.inr (.inr hx))
  · exact Away.opened (K := kitK2) he hh.away hT (sumsVt_kit he) hh.rsp kitD2.okSl H.run.2.1 hBf hend.step.2.2.2.1 E
  · refine f192At_agree (p9 e hee) fun j hj' ↦ ?_
    have hin : InRange y.buf (24 * y.N) (y.elA e + BitVec.ofNat 64 j) := by
      rw [show y.elA e = y.buf + BitVec.ofNat 64 (24 * e) from rfl, add_add_ofNat]
      have : e < y.N := hee
      exact inRange_of_lt _ (by omega)
    have hb := hbyte (.inr hin)
    exact E.join _ (fun h ↦ hb.shared (.inr (.inl (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _))))))
      fun h ↦ hb.shared (.inl (.inl ⟨hT, .inl ⟨hT, .inl h⟩⟩))


end

#guard_axioms sums_pool

end ProverX64V3Clmul.KeccakGkr.Prove
