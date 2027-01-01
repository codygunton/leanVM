module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.OpenJoin
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import ProverX64V3Clmul.KeccakGkr.Prove.EqCall

/-!
# `Witness::prove`'s dispatches: the bytes of a job (x86-64)

For any dispatch site `K` of `prove`:

- `off_disp`: what the dispatch does not write;
- `JobByte`: what a byte of the job is at the head (none of the dispatch's shared bytes, of the runtime's or of its GOT slots, data memory);
  `jobByte_block`, `jobByte_frame`, `jobByte_rd`, `jobByte_ro`: the bytes of the run's blocks, of the frame, the entry's read bytes, a constant's;
- `pub_job`: the publication leaves them; `JobByte.off`, `JobByte.fixed`: what the pool's contract asks of them at `drain`'s call.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- **What the pool, its threads and the runtime's scratches use**, in memory `d` with the lines `lines`: the dispatch's shared bytes (`Disp.Shared`) but the
constants, which no code writes. A job may read those: the linker can make one `tls_index` for the whole module, which the threads' code reads too. -/
def Used [Kraken.Labels] (X : ProverX64V3Clmul.Mle.FillTab.Disp) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  X.W lines d q ∨ ProverX64V3Clmul.Runtime.PubBytes X.it X.cell q ∨ (∃ i < X.T, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q) ∨ X.Work d q

/-- **A byte of the job at the head**, in memory `d` with the lines `lines`, the runtime `σc`: none that the pool or its threads use (`Used`), none of the
runtime's memory or its GOT slots, data memory, off what the dispatch's own code writes; on the call's stack only in the frame from `104`. -/
structure JobByte [Host] (K : DispSite) (c : Call) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (d : MachineData) (q : BitVec 64) : Prop where
  shared : ¬ Used c.X lines d.dmem q
  own : ¬ σc.own q
  map : (d.dmem.get? q).isSome
  got : GotApart q 1
  disp : ¬ (DispW K c d q ∨ (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines d.dmem q)
  stack : scratchRet c.m0 c.n q → c.base.toNat + 104 ≤ q.toNat

/-- The site's slots are in the frame. -/
def SlotsIn (K : DispSite) : Prop := ∀ s ∈ K.slots, s.1 + s.2.1 ≤ 2016

end

public section

variable [Host] {K : DispSite} {c : Call} {bl : List Region} {d : MachineData} {lines : Nat → BitVec 64 × Nat} {σc : RtState}

omit [Host] in
/-- A used byte is shared. -/
theorem used_shared [Kraken.Labels] {X : ProverX64V3Clmul.Mle.FillTab.Disp} {l : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64} (h : Used X l d q) : X.Shared l d q :=
  h.imp_right fun h ↦ h.imp_right fun h ↦ .inr (h.imp_right fun h ↦ .inr (.inr (.inl h)))

/-- **What a dispatch of the site does not write**: a byte that is neither used by the pool nor the runtime's, off the frame's lowest bytes, the site's
slots and the callees' stack. -/
theorem off_dispU (hr : RunAt c lines bl (sp1 c) σc d) {q : BitVec 64} (hS : ¬ Used c.X lines d.dmem q) (ho : ¬ σc.own q)
    (hm : (d.dmem.get? q).isSome) (h16 : ¬ InRange c.base 16 q) (hsl : ∀ s ∈ K.slots, ¬ InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q)
    (hlo : ¬ InRange c.lo (c.S - 8) q) :
    ¬ (DispW K c d q ∨ (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines d.dmem q) := by
  have hdisp := hr.disp
  rintro ((h | h | ⟨s, hs, h⟩ | ⟨hT, h⟩ | h) | ⟨hT, h⟩ | h | h | h)
  · exact hS (.inr (.inl (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))))
  · exact h16 h
  · exact hsl s hs h
  · exact hS (.inl (.inl ⟨hT, .inl h⟩))
  · exact hlo h
  · rcases h with h | ⟨i, -, hi, h⟩
    · exact hS (.inl (.inl ⟨hT, .inr ((Disp.late_iff hdisp.thr).mpr h)⟩))
    · refine hS (.inl (.inl ⟨hT, .inl ⟨hT, .inr (.inl ?_)⟩⟩))
      have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.array (hdisp.pool hT).pool).2
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hpnw
      unfold InRange workerBytes at h ⊢
      unfold workerBytes at h1
      bv_omega
  · exact ho h
  · exact not_isNone_of_isSome hm h
  · obtain ⟨i, hi, h⟩ := h
    exact hS (.inl (.inr (.inr ⟨i, hi, h⟩)))

/-- `off_dispU` for a byte that is not shared. -/
theorem off_disp (hr : RunAt c lines bl (sp1 c) σc d) {q : BitVec 64} (hS : ¬ c.X.Shared lines d.dmem q) (ho : ¬ σc.own q)
    (hm : (d.dmem.get? q).isSome) (h16 : ¬ InRange c.base 16 q) (hsl : ∀ s ∈ K.slots, ¬ InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q)
    (hlo : ¬ InRange c.lo (c.S - 8) q) :
    ¬ (DispW K c d q ∨ (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines d.dmem q) :=
  off_dispU hr (fun h ↦ hS (used_shared h)) ho hm h16 hsl hlo

/-- A byte off the call's stack is none of what the dispatch writes there. -/
theorem off_stack (he : Entry c) (hK : SlotsIn K) {q : BitVec 64} (hns : ¬ scratchRet c.m0 c.n q) :
    ¬ InRange c.base 16 q ∧ (∀ s ∈ K.slots, ¬ InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q) ∧ ¬ InRange c.lo (c.S - 8) q := by
  refine ⟨fun h ↦ hns (frame_scratch he (by unfold InRange at h ⊢; omega)), fun s hs h ↦ hns (frame_scratch he ?_), fun h ↦ hns (he.out_stack h).1⟩
  obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
  have := hK s hs
  rw [e, add_add_ofNat]
  exact inRange_of_lt _ (by omega)

/-- A byte of a block of the run. -/
theorem jobByte_block (he : Entry c) (hK : SlotsIn K) (hr : RunAt c lines bl (sp1 c) σc d) {b : Region} (hb : b ∈ bl) {q : BitVec 64}
    (hin : InRange b.1 b.2 q) : JobByte K c lines σc d q := by
  obtain ⟨ho, hm⟩ := hr.block_off hb hin
  have hns := he.block_not_stack hr hb hin
  have hS := (hr.blOff b hb q hin).1
  obtain ⟨o1, o2, o3⟩ := off_stack he hK hns
  exact ⟨fun h ↦ hS (used_shared h), ho, hm, gotApart_one (hr.frame.rtAt.2.2.2.1 b (hr.blocks b hb).1) hin, off_disp hr hS ho hm o1 o2 o3, fun h ↦ absurd h hns⟩

/-- A byte of the frame from `104`, off the site's slots. -/
theorem jobByte_frame (he : Entry c) (hr : RunAt c lines bl (sp1 c) σc d) {q : BitVec 64} (h1 : c.base.toNat + 104 ≤ q.toNat)
    (h2 : q.toNat < c.base.toNat + 2008) (hsl : ∀ s ∈ K.slots, ¬ InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q) : JobByte K c lines σc d q := by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hst : scratchRet c.m0 c.n q := frame_scratch he (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
  have hS := hr.stackX q (.inl hst)
  have ho : ¬ σc.own q := KeccakGkr.Frame.not_own he.rt hr.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst
  have hm := hr.stackMapped he hst
  refine ⟨fun h ↦ hS (used_shared h), ho, hm, fun l hl i hi hin ↦ he.rt.2.2.2.2.2 l hl i hi ?_, off_disp hr hS ho hm
    (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega) hsl (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega), fun _ ↦ h1⟩
  rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]
  exact hst

/-- **A constant's byte** (`Ro`) that the pool and its threads do not use (`Used`) at the entry. -/
theorem jobByte_ro (he : Entry c) (hK : SlotsIn K) (hr : RunAt c lines bl (sp1 c) σc d) {q : BitVec 64} (hR : Ro c q)
    (hX : ¬ Used c.X c.lines c.m0.dmem q) (hm0 : (c.m0.dmem.get? q).isSome) : JobByte K c lines σc d q := by
  have hns := hR.2.1
  have ho := hr.ro_notOwn hR hm0
  have hm : (d.dmem.get? q).isSome := by rw [hr.ro_get hR hm0]; exact hm0
  have hS : ¬ Used c.X lines d.dmem q := fun hs ↦ by
    rcases hs with (h | h | ⟨i, hi, hin⟩) | h | h | h
    · exact hX (.inl (Disp.W_since (lines := c.lines) hr.started (.inl h)))
    · exact hX (.inl (.inr (.inl h)))
    · rcases hr.linesFrom i hi q hin with h' | h' | ⟨j, hj, h'⟩
      · exact hR.1 h'
      · exact not_unm_of_isSome hm0 h'
      · exact hX (.inl (.inr (.inr ⟨j, hj, h'⟩)))
    · exact hX (.inr (.inl h))
    · exact hX (.inr (.inr (.inl h)))
    · exact hX (.inr (.inr (.inr (Disp.work_since hr.started h))))
  obtain ⟨o1, o2, o3⟩ := off_stack he hK hns
  exact ⟨hS, ho, hm, hR.2.2.2.2.2.2, off_dispU hr hS ho hm o1 o2 o3, fun h ↦ absurd h hns⟩

/-- A byte that the function only reads. -/
theorem jobByte_rd (he : Entry c) (hK : SlotsIn K) (hr : RunAt c lines bl (sp1 c) σc d) {q : BitVec 64} (hR : c.Rd q) :
    JobByte K c lines σc d q := jobByte_ro he hK hr (he.ro hR) (fun h ↦ (he.rdX q hR).1 (used_shared h)) (he.rdMap q hR)

/-- **What the publication leaves of the job's memory**: each byte of the job as at the head, and the GOT slot of a function of the runtime. -/
theorem pub_job (hI : ProverX64V3Clmul.DispKit.HeadInv K.kit c σc lines d) {sl : List (Nat × Nat × DVal)} {d' : DataMem}
    (hk : ProverX64V3Clmul.DispKit.PubKeep K.kit c sl d d') {l : Label} (hl : l ∈ runtimeSyms) {q : BitVec 64}
    (hq : JobByte K c lines σc d q ∨ InRange (gotAddr l) 8 q) : d'.get? q = d.dmem.get? q := by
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
    exact (ProverX64V3Clmul.DispKit.pub_offRt hI h).2 l hl j hj (ProverX64V3Clmul.Mle.FillTab.inRange_self _)

section
variable {n Sd : Nat} {o m : MachineData}

omit [Host] in
/-- The pool's bytes are used bytes. -/
theorem used_poolBytes [Kraken.Labels] {X : ProverX64V3Clmul.Mle.FillTab.Disp} {σ : RtState} {l : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64} (hthr : σ.thr = X.thr)
    (hq : PoolBytes σ X.T X.p X.wp X.cell X.tbs d q) : Used X l d q := by
  rcases hq with (hq | hq | hq | hq | hq) | hq
  · exact .inl (.inl ⟨hq.1, .inl hq⟩)
  · exact .inr (.inl (.inl (.inl hq)))
  · exact .inr (.inl (.inl (.inr (.inl hq))))
  · exact .inr (.inl (.inr (.inr hq)))
  · exact .inr (.inl (.inl (.inr (.inr hq))))
  · refine .inr (.inr (.inr ?_))
    unfold ProverX64V3Clmul.Mle.FillTab.Disp.Work
    unfold WorkerMem StartMem at hq ⊢
    rw [hthr] at hq
    exact hq

theorem JobByte.notPool (hr : RunAt c lines bl (sp1 c) σc d) {q : BitVec 64} (hq : JobByte K c lines σc d q) :
    ¬ PoolBytes σc c.X.T c.X.p c.X.wp c.X.cell c.X.tbs d.dmem q := fun hb ↦
  hq.shared (used_poolBytes hr.disp.thr hb)

/-- **The job's bytes at `drain`'s call** `m`, as the pool's contract asks: off `drain`'s stack, the workers' numbers, the bytes that no claim may
touch and the runtime's memory. -/
theorem JobByte.off (he : Entry c) (hr : RunAt c lines bl (sp1 c) σc d) (hT : 2 ≤ c.X.T) (hSd : Sd + drainFrame + 8 ≤ c.S)
    (HP : ProverX64V3Clmul.DispKit.OpenPre K.kit c σc lines d) (OF : ProverX64V3Clmul.DispKit.OpenFacts K.kit c σc lines n Sd d o m)
    {q : BitVec 64} (hq : JobByte K c lines σc d q) (slot : BitVec 64 → Prop) (stk mem) :
    let D := dispOf c.rt Sd c.X.T c.X.tbs c.X.off (K.kit.job c n) c.X.cell σc lines 0 m slot (fun _ ↦ False) AtStop stk mem
    ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q := by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hrsp : rspOf m = c.base + 8#64 := OF.rsp
  obtain ⟨f1, f2⟩ := free_byte (rt := c.rt) (S' := Sd) (job := K.kit.job c n) (c0 := 0) (stk := stk) (mem := mem) (slot := slot)
    (priv := fun _ ↦ False) (stop := AtStop) (sc := ⟨c.X.tbs, c.X.off, lines⟩) hT HP.E OF.sinceV OF.rdi (hq.notPool hr) hq.got fun h ↦ h
  refine ⟨fun hs ↦ ?_, f2, f1, hq.own, hq.got, fun i hi hs ↦ hq.shared (hs.elim (fun hs ↦ .inr (.inr (.inl ⟨i, hi, hs⟩)))
    fun hs ↦ .inl (.inr (.inr ⟨i, hi, hs⟩)))⟩
  have hs : scratch m (Sd + drainFrame) q := hs
  have hsR : scratchRet m (Sd + drainFrame) q := by unfold scratch at hs; unfold scratchRet; unfold InRange at hs ⊢; omega
  have h1 := hq.stack ((stk_iff he).mp (OF.scr q hsR))
  have h8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have e1 : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat = c.base.toNat + 8 - (Sd + drainFrame) := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
  unfold scratch at hs
  rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hs
  omega

/-- **The bytes of a block that the claims write** are none that the pool's code reads. -/
theorem JobByte.fixed (he : Entry c) (hK : SlotsIn K) (hr : RunAt c lines bl (sp1 c) σc d) (hT : 2 ≤ c.X.T) (hvt : ProveVt c.Rd c.m0.dmem K.vt K.tramp)
    (OF : ProverX64V3Clmul.DispKit.OpenFacts K.kit c σc lines n Sd d o m) {b : Region} (hb : b ∈ bl) {q : BitVec 64} (hin : InRange b.1 b.2 q)
    {slot : BitVec 64 → Prop} (hsl : ∀ q, ¬ slot q) (stk mem) :
    ¬ (dispOf c.rt Sd c.X.T c.X.tbs c.X.off (K.kit.job c n) c.X.cell σc lines 0 m slot (fun _ ↦ False) AtStop stk mem).Fixed q := by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hq := jobByte_block (K := K) he hK hr hb hin
  refine free_write (rt := c.rt) (S' := Sd) (σ := σc) (sc := ⟨c.X.tbs, c.X.off, lines⟩) (md := m) (job := K.kit.job c n)
    (lines := lines) (c0 := 0) (stk := stk) (mem := mem) (slot := slot) (priv := fun _ ↦ False) (stop := AtStop) (hq.notPool hr) hq.got
    (fun hv ↦ ?_) (fun hs ↦ ?_) (hsl q) fun ht ↦ (hr.blOff b hb q hin).1 (Disp.shared_of_ro hT ht)
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hv
    have hrd := hvt.2.2 (40 + i) (by omega)
    rw [← add_add_ofNat] at hrd
    exact (hr.rdByte he hrd (he.rdMap _ hrd)).2 _ hb hin
  · rw [show rspOf m = c.base + 8#64 from OF.rsp] at hs
    refine he.block_not_stack hr hb hin (frame_scratch he ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ 8 (by omega)]; omega), toNat_add_ofNat _ 8 (by omega)] at hs
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega

end

end

#guard_axioms JobByte.off
#guard_axioms JobByte.fixed

end ProverX64V3Clmul.KeccakGkr.Prove
