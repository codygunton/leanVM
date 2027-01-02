module

public import ProverX64V3Clmul.Runtime.DispKit.Spec
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.ClaimIn

/-!
# Inline pool dispatches: a dispatch from the store that opens it (x86-64)

The pool lets its workers run claims from the store that opens the dispatch (`Pool::entry` from closed to open) on. So a dispatch under the
pool's contract (`DispatchAt`) starts there, and not at `drain`'s call. For a site of the kit:

- `OpenPre`: what the site's caller knows at the head besides `HeadInv`: the pool's entry facts (`EntryOk`), the head's frame its stack;
- `openFacts`: from the opening's memory (`PubMemO`, `open_step`) and the sequential view `m` of `drain`'s call, what the contract asks of the
  pool, the runtime and the stack (`OpenFacts`);
- `WaitMem`: what the claims and the pool did up to there, from `DrainEnd` or, for claims that keep blocks, from `LocalReal`;
- `wait_keeps`, `after_wait_of`, `after_waitMem`, `after_wait`: from the end of the site's wait (`DrainEnd`, `Waited`, `Woken`) through the locks' release to the dispatch's end
  (`OpenEnd`). Workers may have started during the dispatch, so the workers' array is not as at the head: `CallSince` and `PoolIdle` say what it is.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubOff)
open ProverX64V3Clmul.Trace (apart_of_not_inRange)

@[expose] public section

/-- **A byte that a dispatch's own code does not write**: none of the call's stack, not `IN_TASK`, none of the pool's memory. -/
def OffPub [Kraken.Labels] (K : DispSite) (c : DispCtx) (d0 : DataMem) (q : BitVec 64) : Prop :=
  ¬ K.Stk c q ∧ q ≠ c.X.it ∧ ¬ PoolMem c.X.p c.X.wp c.X.T d0 q

/-- **The head as the pool's entry**: `EntryOk` with the call's stack from `c.lo` up to the frame's lowest `24` bytes; the vtable's slot none of what
a late worker writes, the workers' `WORKER_ID` and `SCRATCH` cells and the words that only the threads' code reads none of what the dispatch's own
code writes, and what a late worker writes none of the stack, `IN_TASK`, the statics and the dispatcher's `WORKER_ID`. -/
structure OpenPre [Kraken.Labels] (K : DispSite) (c : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) : Prop where
  E : EntryOk c.rt (c.S + 8) σc c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, lines⟩ [] (addrOf K.vt) d0
  vtL : ∀ q, InRange (addrOf K.vt + BitVec.ofNat 64 vtableCall) 8 q → ¬ LateMem σc c.X.T c.X.tbs q
  ids : ∀ q, IdMem c.X.T σc.tls q → OffPub K c d0.dmem q
  cells : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q → OffPub K c d0.dmem q
  ro : ∀ q, ThreadRo q → OffPub K c d0.dmem q
  late : ∀ q, LateMem σc c.X.T c.X.tbs q → ¬ K.Stk c q ∧ q ≠ c.X.it ∧ ¬ ProverX64V3Clmul.Runtime.Statics q ∧ ¬ InRange c.X.cell 8 q

/-- **What the pool's contract asks at the opening** `o`, with `m` the sequential view of `drain`'s call, for `Sd` bytes of stack for the claims. -/
structure OpenFacts [Host] (K : DispSite) (c : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (n Sd : Nat) (d0 : MachineData)
    (o m : MachineData) : Prop where
  memO : PubMemO K c n d0 o.dmem
  memV : PubMemO K c n d0 m.dmem
  rsp : rspOf m = c.base + 8#64
  rdi : reg m .rdi = c.X.p
  sinceO : CallSince c.X.T c.X.p c.X.wp [] σc lines d0.dmem σc lines o.dmem
  sinceV : CallSince c.X.T c.X.p c.X.wp [] σc lines d0.dmem σc lines m.dmem
  rtO : RtAt c.rt σc o.dmem
  rtV : RtAt c.rt σc m.dmem
  tls : TlsScratch σc c.X.T c.X.tbs c.X.off lines m.dmem
  scr : ∀ q, scratchRet m (Sd + drainFrame) q → K.Stk c q
  loc : ∀ q, scratchRet m (Sd + drainFrame) q → OffRt σc c.X.T c.X.tbs c.X.off lines q ∧ GotApart q 1
  pre : DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m
  there : PoolThere Sd c.X.T c.X.tbs c.X.off c.X.cell σc lines (K.job c n) c.X.wp m
  live : PoolLive σc c.X.p c.X.wp c.X.T o.dmem
  array : WordAt o.dmem (c.X.p + BitVec.ofNat 64 poolWorkers) 8 c.X.wp.toNat ∧ WordAt o.dmem (c.X.p + BitVec.ofNat 64 poolWorkersLen) 8 c.X.T
  stk : ∀ q, InRange (c.base + 16#64 - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q → (o.dmem.get? q).isSome
  top : ∀ q, InRange (c.base + 16#64) 8 q → (o.dmem.get? q).isSome
  bar : ∀ slot, (∀ q, ¬ slot q) → ∀ stop stk mem,
    BarFix (dispOf c.rt Sd c.X.T c.X.tbs c.X.off (K.job c n) c.X.cell σc lines 0 m slot (fun _ ↦ False) stop stk mem)

/-- **What a dispatch did up to the end of the site's wait**, from the sequential view `m` of `drain`'s call to the memory `d2`: a byte that is none of
the callees' stack, the pool's counts, what a late worker writes, the runtime's memory and the job's output `Bf` is as in the view; nothing but the
runtime's memory was unmapped; the runtime's step; the workers' numbers. -/
structure WaitMem [Kraken.Labels] (c : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (Bf : BitVec 64 → Prop) (Sd : Nat) (m : MachineData)
    (d2 : DataMem) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) : Prop where
  keep : ∀ q, ¬ scratch m (Sd + drainFrame) q →
    (∀ {o}, o + 8 ≤ poolBytes → o + 8 ≤ 392 → ¬ InRange (c.X.p + BitVec.ofNat 64 o) 8 q) → ¬ RtMem σc c.X.T lines m.dmem q →
    ¬ LateFree σc c.X.wp c.X.T c.X.tbs q → ¬ Bf q → d2.get? q = m.dmem.get? q
  kept : KeptOff (RtMem σc c.X.T lines m.dmem) m.dmem d2
  step : RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σ' lines' m { m with dmem := d2 }
  ids : ∀ wp : BitVec 64, WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8 wp.toNat →
    WorkerIdsSet c.X.T wp c.X.tbs m.dmem → WorkerIdsSet c.X.T wp c.X.tbs d2

/-- **The dispatch's end** (`K.done`) from the end `st` of the site's wait and the head's `d0`: RSP region `0`'s `16`, the direction flag clear,
`K.outRegs`; the join wrote only `IN_TASK` and the `Pool`; memory since the head changed only in `DispW`, the output `Bf`, what a late worker writes
and the runtime's memory; the pool idle again. -/
structure OpenEnd [Host] (K : DispSite) (k : Nat) (c : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (Bf : BitVec 64 → Prop)
    (d0 : MachineData) (d2 : DataMem) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.done)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c d0
  kept : KeptOff (RtMem σc c.X.T lines d0.dmem) d0.dmem st.data.dmem
  same : SameOutside d0.dmem st.data.dmem fun q ↦ DispW K c d0 q ∨ Bf q ∨ LateFree σc c.X.wp c.X.T c.X.tbs q ∨ RtMem σc c.X.T lines d0.dmem q
  join : ∀ q, q ≠ c.X.it → ¬ InRange c.X.p poolBytes q → st.data.dmem.get? q = d2.get? q
  it : st.data.dmem.get? c.X.it = some 0
  since : CallSince c.X.T c.X.p c.X.wp [] σc lines d0.dmem σ' lines' st.data.dmem
  idle : PoolIdle c.X.p c.X.wp c.X.T st.data.dmem
  tls : TlsScratch σ' c.X.T c.X.tbs c.X.off lines' st.data.dmem
  rt : RtAt c.rt σ' st.data.dmem

end

public section

variable [Host] {c : DispCtx} {K : DispSite} {lines : Nat → BitVec 64 × Nat}
  {σc : RtState} {d0 : MachineData} {n : Nat}

omit [Host] in
/-- A byte of the `Pool` outside one of its words. -/
theorem not_pool_word {p : BitVec 64} (hnw : NoWrap p poolBytes) {i o : Nat} (hi : i < poolBytes) (ho : o + 8 ≤ poolBytes)
    (h : i < o ∨ o + 8 ≤ i) : ¬ InRange (p + BitVec.ofNat 64 o) 8 (p + BitVec.ofNat 64 i) := fun hin ↦ by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi ho
  unfold InRange at hin
  bv_omega

omit [Host] in
/-- A word of the `Pool` lies in it. -/
theorem pool_word {p q : BitVec 64} {o : Nat} (ho : o + 8 ≤ poolBytes) (hq : InRange (p + BitVec.ofNat 64 o) 8 q) : InRange p poolBytes q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  rw [add_add_ofNat]
  exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)

/-- **`PubMemO` holds on** across what the site's window writes up to `drain`'s call: the frame's lowest `16` bytes, the generation, `Pool::entry`. -/
theorem PubMemO.view (hI : HeadInv K c σc lines d0) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true) {d1 d : DataMem} (hM : PubMemO K c n d0 d1)
    (hk : Kept d1 d)
    (hs : SameOutside d1 d fun q ↦ InRange c.base 16 q ∨ InRange c.X.p 8 q ∨ InRange (c.X.p + BitVec.ofNat 64 256) 8 q) :
    PubMemO K c n d0 d := by
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f24
  have PP := hI.pool hT
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
  have hanw := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
  have hfr : ∀ q, InRange c.base 16 q → InRange c.base K.fsz q := fun q hq ↦ by unfold InRange at hq ⊢; omega
  have hshP : ∀ q, InRange c.X.p poolBytes q → c.X.Shared lines d0.dmem q := fun q hq ↦ .inl (.inl ⟨hT, hT, .inl hq⟩)
  have hG : ∀ q, InRange c.X.p 8 q ∨ InRange (c.X.p + BitVec.ofNat 64 256) 8 q → InRange c.X.p poolBytes q := fun q hq ↦
    hq.elim (fun hq ↦ pool_word (o := 0) (by decide) (by simpa using hq)) (pool_word (by decide))
  have hsh : ∀ q, c.X.Shared lines d0.dmem q → ¬ InRange c.X.p poolBytes q → d.get? q = d1.get? q := fun q hq hnp ↦
    hs q fun h ↦ h.elim (fun h16 ↦ hI.stackX q (hf.frame_stk (hfr q h16)) hq) fun h ↦ hnp (hG q h)
  have hpb : ∀ i < poolBytes, 8 ≤ i → (i < 256 ∨ 264 ≤ i) →
      d.get? (c.X.p + BitVec.ofNat 64 i) = d1.get? (c.X.p + BitVec.ofNat 64 i) := fun i hi h8 he ↦ hs _ fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact hI.stackX _ (hf.frame_stk (hfr _ hq)) (hshP _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
    · exact not_pool_word (o := 0) hpnw hi (by decide) (.inr h8) (by simpa using hq)
    · exact not_pool_word hpnw hi (by decide) he hq
  have hP : ∀ {o m v : Nat}, 8 ≤ o ∧ o + m ≤ poolBytes ∧ (o + m ≤ 256 ∨ 264 ≤ o) → WordAt d1 (c.X.p + BitVec.ofNat 64 o) m v →
      WordAt d (c.X.p + BitVec.ofNat 64 o) m v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_add_ofNat]
    exact hpb _ (by omega) (by omega) (by omega)
  refine ⟨⟨fun q hq ↦ hk q (hM.keep.kept q hq), fun q hq ↦ ?_,
    (hsh _ (shared_it rfl) fun hin ↦ PP.itApart ⟨hT, .inl hin⟩).trans hM.keep.it,
    fun q hq hin ↦ (hs q fun h ↦ h.elim (fun h16 ↦ hq (.inr (.inl h16))) fun h ↦ hq (.inr (.inr (.inr (.inl ⟨hT, hT, .inl (hG q h)⟩))))).trans
      (hM.keep.frame q hq hin), fun s hs' ↦ ?_⟩, fun i hi hn' ↦ ?_, fun q hq ↦ ?_,
    hP (by decide) hM.data, hP (by decide) hM.vt, hP (by decide) hM.tasks, hP (by decide) hM.counter, hP (by decide) hM.exited,
    hP (by decide) hM.lock⟩
  · exact (hs q fun h ↦ h.elim (fun h16 ↦ hq (.inr (.inl (hfr q h16)))) fun h ↦ hq (.inr (.inr (.inl ⟨hT, hT, .inl (hG q h)⟩)))).trans
      (hM.keep.same q hq)
  · have hsl' := List.all_eq_true.mp hsl s hs'
    simp only [decide_eq_true_eq] at hsl'
    refine (hM.keep.slots s hs').of_agree fun i hi ↦ hs _ fun h ↦ ?_
    rw [add_add_ofNat] at h
    have hb : (c.base + BitVec.ofNat 64 (s.1 + i)).toNat = c.base.toNat + (s.1 + i) := hf.base_add (by omega)
    rcases h with h16 | h
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at h16
      omega
    · exact hI.stackX _ (hf.frame_stack (by omega)) (hshP _ (hG _ h))
  · unfold PubOff at hn'
    exact (hpb i hi (by omega) (by omega)).trans (hM.pool i hi (by unfold PubOff; omega))
  · exact (hsh q (.inl (.inl ⟨hT, hT, .inr (.inl hq)⟩)) (ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers hpnw hanw hq)).trans
      (hM.arr q hq)

/-- **What the publication leaves as it was**: a byte that the dispatch's own code does not write. -/
theorem PubKeep.off (hI : HeadInv K c σc lines d0) {sl : List (Nat × Nat × DVal)} {d : DataMem} (hk : PubKeep K c sl d0 d) {q : BitVec 64}
    (h : OffPub K c d0.dmem q) : d.get? q = d0.dmem.get? q := hk.same q fun hx ↦ by
  rcases hx with hx | hx | hx | hx
  · exact h.2.1 hx
  · exact h.1 (hI.fr.frame_stk hx)
  · exact h.2.2 hx.2
  · exact h.1 (hI.fr.out_stack hx).1

/-- What the publication writes is none of the runtime's memory and apart from its GOT slots. -/
theorem pub_offRt (hI : HeadInv K c σc lines d0) {q : BitVec 64}
    (hx : q = c.X.it ∨ InRange c.base K.fsz q ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨ InRange c.lo (c.S - 8) q) :
    ¬ σc.own q ∧ GotApart q 1 := by
  have hS : ∀ {q}, K.Stk c q → ¬ σc.own q ∧ GotApart q 1 := fun {q} hq ↦ ⟨hI.stkOwn q hq, fun l hl i hi hin ↦
    hI.stkGot l hl i hi (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin ▸ hq)⟩
  rcases hx with hx | hx | hx | hx
  · exact ⟨(hI.own q (shared_it hx)).1, hI.got (.inl hx)⟩
  · exact hS (hI.fr.frame_stk hx)
  · exact ⟨(hI.own q (.inl (.inl hx))).1, hI.got (.inr hx)⟩
  · exact hS (hI.fr.out_stack hx).1

/-- The runtime's state across the publication. -/
theorem PubKeep.rtAt (hI : HeadInv K c σc lines d0) {sl : List (Nat × Nat × DVal)} {d : DataMem} (hk : PubKeep K c sl d0 d) : RtAt c.rt σc d :=
  ProverX64V3Clmul.Runtime.RtAt.of_same hI.rt hk.kept hk.same (fun _ hq ↦ (pub_offRt hI hq).1)
    fun l hl i hi hq ↦ (pub_offRt hI hq).2 l hl i hi (inRange_self _)

omit [Host] in
/-- The workers' scratches across writes off their cells. -/
theorem tls_of_same [Kraken.Labels] {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {d d' : DataMem} {R : BitVec 64 → Prop}
    (h : TlsScratch σ T tbs off lines d) (hk : Kept d d') (hs : SameOutside d d' R)
    (hr : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → ¬ R q) : TlsScratch σ T tbs off lines d' := fun i hi ↦
  ⟨(h i hi).1.of_sameOutside hk hs fun j hj _ ↦ hr i hi _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hj), (h i hi).2.1, (h i hi).2.2.1,
    (h i hi).2.2.2.1, (h i hi).2.2.2.2.1, fun p hp ↦ ((h i hi).2.2.2.2.2.1 p hp).imp_left (hk p), (h i hi).2.2.2.2.2.2⟩

/-- **The publication as the pool's contract counts it**: nothing handed out, no worker started, the array where it was. -/
theorem PubMemO.since (hI : HeadInv K c σc lines d0) (H : OpenPre K c σc lines d0) {d : DataMem} (hM : PubMemO K c n d0 d) :
    CallSince c.X.T c.X.p c.X.wp [] σc lines d0.dmem σc lines d :=
  ⟨fun q _ hq ↦ hM.keep.kept q hq, fun q hq ↦ .inl (.inl hq), fun w hw q hq ↦ .inl (.inr (.inr ⟨w, hw, hq⟩)), ⟨rfl, rfl⟩,
    wordOf_congr fun i hi ↦ by
      rw [add_add_ofNat]
      have hw : poolWorkers = 576 := rfl
      have hpb : poolBytes = 640 := rfl
      exact hM.pool _ (by omega) (by unfold PubOff; omega),
    fun i hi ho ↦ by
      by_cases hT : 2 ≤ c.X.T
      · refine (Woken.of_kept (thr := σc.thr) hM.arr).started (fun q hq ↦ hM.arr q ?_) hi ho
        have := Nat.mul_le_mul_left workerBytes hT
        unfold InRange workerBytes at hq ⊢
        unfold workerBytes at this
        omega
      · obtain rfl : i = 0 := by omega
        refine (Woken.of_kept (thr := σc.thr) hM.arr).started (fun q hq ↦ hM.arr q ?_) hi ho
        unfold InRange workerBytes at hq ⊢
        omega,
    fun hw ↦ hw.of_same (fun _ q hq ↦ hM.arr q hq) fun q hq ↦ hM.keep.off hI (H.ids q hq)⟩

omit [Host] in
/-- The call's stack from `c.lo` up to the frame's lowest `24` bytes, as the head's `scratchRet`. -/
theorem head_scratchRet (hf : FrameOk K c) {d : MachineData} (hr : rspOf d = c.base + 16#64) {q : BitVec 64} :
    scratchRet d (c.S + 8) q ↔ c.lo.toNat ≤ q.toNat ∧ q.toNat < c.base.toNat + 24 := by
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8
  have h1 : (c.base + 16#64).toNat = c.base.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have e1 : (c.base + 16#64 - BitVec.ofNat 64 (c.S + 8)).toNat = c.lo.toNat := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  unfold scratchRet
  rw [hr, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1]
  omega

/-- **`drain`'s precondition** in the sequential view. -/
theorem PubMemO.drainPre (hI : HeadInv K c σc lines d0) (hT : 2 ≤ c.X.T) (hdata : dataOk K = true) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    {m : MachineData} (hM : PubMemO K c n d0 m.dmem) (hrsp : rspOf m = c.base + 8#64) (hrdi : reg m .rdi = c.X.p) (hdf : m.df = false) :
    DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m := by
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8; have := hf.al
  have PP := hI.pool hT
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine ⟨stackOk_of hf hrsp hSd fun q hq ↦ hM.keep.kept q (hI.stkMapped q hq), by rw [hrsp, hbase]; omega,
    ProverX64V3Clmul.Runtime.TopologyAt.of_agree hI.pub.topo fun i hi ↦ ?_, ?_, ?_, ?_, ?_, hI.pub.w0, hdf⟩
  · obtain ⟨a, b, e⟩ := statics_shared hI hT (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
    exact hM.keep.shared hI a b e
  · show NoWrap (reg m .rdi) poolBytes
    rw [hrdi]; exact (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
  · show WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 0
    rw [hrdi]; exact hM.counter
  · show JobAt (reg m .rdi) (K.job c n) m.dmem
    rw [hrdi]
    refine ⟨fun h0 ↦ ?_, hM.data, hM.vt, hM.tasks, hI.vt.1.1.of_agree fun i hi ↦ ?_, hI.vt.1.2⟩
    · simp only [dataOk, decide_eq_true_eq] at hdata
      have := congrArg BitVec.toNat h0
      rw [show (K.job c n).data = c.base + BitVec.ofNat 64 K.data from rfl, toNat_add_ofNat _ _ (by omega)] at this
      simp at this
      omega
    · exact hM.keep.keepOff hI (hI.vt.2 i hi).1 (hI.vt.2 i hi).2
  · refine hI.pub.cellW.of_agree fun i hi ↦ ?_
    have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) := ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
    exact hM.keep.shared hI (.inr (.inr (.inr hin))) (fun hm ↦ PP.cellApart i hi hm.2) fun he' ↦ hI.pub.itCell (he' ▸ hin)

/-- **The facts of a dispatch at its opening** (`OpenFacts`): the opening's memory `o` (`open_step`), and `m` the sequential view of `drain`'s call,
which changes the frame's lowest `16` bytes, the generation and `Pool::entry`. -/
theorem openFacts (hI : HeadInv K c σc lines d0) (H : OpenPre K c σc lines d0) (hr0 : rspOf d0 = c.base + 16#64) (hT : 2 ≤ c.X.T)
    (hsl : slotsOk K = true) (hdata : dataOk K = true) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) {o m : MachineData}
    (hO : PubMemO K c n d0 o.dmem) (hrsp : rspOf m = c.base + 8#64) (hrdi : reg m .rdi = c.X.p) (hdf : m.df = false) (hk : Kept o.dmem m.dmem)
    (hs : SameOutside o.dmem m.dmem fun q ↦ InRange c.base 16 q ∨ InRange c.X.p 8 q ∨ InRange (c.X.p + BitVec.ofNat 64 256) 8 q) :
    OpenFacts K c σc lines n Sd d0 o m := by
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8
  have PP := hI.pool hT
  have hM : PubMemO K c n d0 m.dmem := hO.view hI hT hsl hk hs
  have hpre := hM.drainPre hI hT hdata hSd hrsp hrdi hdf
  have h8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have h16 : (c.base + 16#64).toNat = c.base.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have hscr : ∀ q, scratchRet m (Sd + drainFrame) q → K.Stk c q := fun q hq ↦ scratchRet_stk hf hrsp hSd hq
  have e1 : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat = c.base.toNat + 8 - (Sd + drainFrame) := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : ∀ q, scratchRet m (Sd + drainFrame) q → scratchRet d0 (c.S + 8) q := fun q hq ↦ by
    have hlo := (hf.stk_iff.mp (hscr q hq)).1
    unfold scratchRet at hq
    rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
    exact (head_scratchRet hf hr0).mpr ⟨hlo, by omega⟩
  have hsite : ∀ slot, (∀ q, ¬ slot q) → SiteOn d0 m (c.S + 8) Sd c.X.p slot (fun _ ↦ False) := fun slot hsl ↦
    ⟨hrdi, hpre.1, hsub, fun q hq ↦ hq.elim (fun hq ↦ absurd hq (hsl q)) False.elim⟩
  have hlive : ∀ b ∈ σc.live, (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∉ ([] : List (BitVec 64 × Nat)) → b ∈ σc.live := fun b hb _ _ ↦ hb
  have hL0 := hO.since hI H
  have hL := hM.since hI H
  have hwords : ∀ {d : DataMem}, PubMemO K c n d0 d → WordAt d (c.X.p + BitVec.ofNat 64 poolWorkers) 8 c.X.wp.toNat ∧
      WordAt d (c.X.p + BitVec.ofNat 64 poolWorkersLen) 8 c.X.T := fun {d} h ↦ by
    have hw := ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool
    have hwo : ∀ {o v : Nat}, 560 ≤ o ∧ o + 8 ≤ poolBytes → WordAt d0.dmem (c.X.p + BitVec.ofNat 64 o) 8 v →
        WordAt d (c.X.p + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [add_add_ofNat]
      exact h.pool _ (by omega) (by unfold PubOff; omega)
    exact ⟨hwo (by decide) hw.1, hwo (by decide) hw.2⟩
  have hstkM : ∀ q, K.Stk c q → (o.dmem.get? q).isSome := fun q hq ↦ hO.keep.kept q (hI.stkMapped q hq)
  refine ⟨hO, hM, hrsp, hrdi, hL0, hL, hO.keep.rtAt hI, hM.keep.rtAt hI,
    tls_of_same hI.tls hM.keep.kept hM.keep.same fun i hi q hq hx ↦ ?_, hscr, fun q hq ↦ ?_, hpre,
    poolThere_of_since (sc := ⟨c.X.tbs, c.X.off, lines⟩) hT H.E hL (hsite (fun _ ↦ False) fun _ h ↦ h) (fun q hq ↦ ⟨?_, H.vtL q hq⟩) hlive
      (hwords hM).1 (hwords hM).2 fun q hq ↦ hM.keep.off hI (H.ro q hq),
    (since_facts (sc := ⟨c.X.tbs, c.X.off, lines⟩) hT H.E hL0 hlive).live, hwords hO, fun q hq ↦ hstkM q ?_, fun q hq ↦ hstkM q ?_,
    fun slot hsl stop stk mem ↦ barFix_of_since (sc := ⟨c.X.tbs, c.X.off, lines⟩) hT H.E hL (hsite slot hsl)⟩
  · have ho := H.cells i hi q hq
    rcases hx with hx | hx | hx | hx
    · exact ho.2.1 hx
    · exact ho.1 (hf.frame_stk hx)
    · exact ho.2.2 hx.2
    · exact ho.1 (hf.out_stack hx).1
  · have hst := hscr q hq
    have hg : GotApart q 1 := fun l hl i hi hin ↦ hI.stkGot l hl i hi (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin ▸ hst)
    exact ⟨⟨hI.stkOwn q hst, hg, fun i hi h ↦ h.elim (fun h ↦ (H.cells i hi q h).1 hst) fun h ↦ hI.stackX q hst (.inl (.inr (.inr ⟨i, hi, h⟩)))⟩, hg⟩
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact fun hm ↦ (hI.vt.2 i hi).2 (.inl (.inl ⟨hT, hm⟩))
  · have hq : InRange (c.base + 16#64 - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q := hq
    rw [show c.base + 16#64 - 8#64 = c.base + 8#64 by bv_omega] at hq
    refine hscr q ?_
    unfold scratchRet
    rw [hrsp]
    exact hq
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), h16] at hq
    exact hf.frame_stk (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)


/-! ## From the end of the wait -/

section
variable {Sd : Nat} {o m : MachineData} {eff : Claim → DataMem → DataMem} {Bf : BitVec 64 → Prop} {d2 : DataMem} {σ' : RtState}
  {lines' : Nat → BitVec 64 × Nat}

/-- **What a dispatch leaves as at the view of the call**: a byte that is none of the callees' stack, the pool's counts, what a late worker writes,
the runtime's memory and the job's output. -/
theorem wait_keeps (hrdi : reg m .rdi = c.X.p) (heff : ∀ cl d, SameOutside d (eff cl d) Bf)
    (hend : DrainEnd Sd c.X.T (K.job c n) 0 eff (LateFree σc c.X.wp c.X.T c.X.tbs) c.rt σc c.X.tbs c.X.off lines m { m with dmem := d2 } σ' lines')
    {q : BitVec 64} (e1 : ¬ scratch m (Sd + drainFrame) q)
    (e2 : ∀ {o}, o + 8 ≤ poolBytes → o + 8 ≤ 392 → ¬ InRange (c.X.p + BitVec.ofNat 64 o) 8 q) (e3 : ¬ RtMem σc c.X.T lines m.dmem q)
    (e4 : ¬ LateFree σc c.X.wp c.X.T c.X.tbs q) (e5 : ¬ Bf q) : d2.get? q = m.dmem.get? q := by
  obtain ⟨cs, -, hso⟩ := hend.run
  have h1 : d2.get? q = (runClaims eff cs m.dmem).get? q := hso q fun hc ↦ by
    rcases hc with hc | (hc | hc | hc) | hc | hc
    · exact e1 hc
    · rw [hrdi] at hc; exact e2 (o := poolCounter) (by decide) (by decide) hc
    · rw [hrdi] at hc; exact e2 (by decide) (by decide) hc
    · rw [hrdi] at hc; exact e2 (by decide) (by decide) hc
    · exact e4 hc
    · exact e3 hc.1
  exact h1.trans (ProverX64V3Clmul.Runtime.runClaims_get?_of (W := fun _ ↦ Bf) heff (fun _ ↦ e5) cs m.dmem)

/-- `DrainEnd` says so for claims that keep no block. -/
theorem _root_.ProverAsm.Runtime.DrainEnd.waitMem (hend : DrainEnd Sd c.X.T (K.job c n) 0 eff (LateFree σc c.X.wp c.X.T c.X.tbs) c.rt σc c.X.tbs c.X.off lines m
    { m with dmem := d2 } σ' lines') (hrdi : reg m .rdi = c.X.p) (heff : ∀ cl d, SameOutside d (eff cl d) Bf) : WaitMem c σc lines Bf Sd m d2 σ' lines' :=
  ⟨fun _ e1 e2 e3 e4 e5 ↦ wait_keeps hrdi heff hend e1 e2 e3 e4 e5, hend.saved.2, hend.step, hend.ids⟩

/-- **`LocalReal` says so too**, for claims that share nothing and may keep blocks: each writes its bytes `W c`, all of them in the output. The
workers' scratch lines are the old ones. -/
theorem _root_.ProverAsm.Runtime.LocalReal.waitMemL {W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {γ : Ghost}
    {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop} {stk : Nat → BitVec 64} {mem : DataMem}
    (h : LocalReal (dispOf c.rt Sd c.X.T c.X.tbs c.X.off (K.job c n) c.X.cell σc lines 0 m slot priv stop stk mem) False W Q γ d2)
    (hwp : WordAt m.dmem (c.X.p + BitVec.ofNat 64 poolWorkers) 8 c.X.wp.toNat) (hrdi : reg m .rdi = c.X.p)
    (hW : ∀ cl q, ClaimOf c.X.T n cl → W cl q → Bf q) :
    ∃ (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)) (lines' : Nat → BitVec 64 × Nat), Tiles c.X.T 0 n cs ∧ (∀ cl ∈ cs, Q cl (gs cl) d2 ∧ ∀ b ∈ gs cl, b ∈ γ.rt.live ∧ (∀ w < c.X.T, b ∉ lineTok (lines' w)) ∧
      (b ∉ σc.live ∨ ∃ w < c.X.T, b ∈ lineTok (lines w))) ∧ (∀ cl ∈ cs, ∀ cl' ∈ cs, cl ≠ cl' → ∀ b ∈ gs cl, b ∉ gs cl') ∧
      WaitMem c σc lines Bf Sd m d2 γ.rt lines' ∧ Woken c.X.T c.X.wp σc.thr m.dmem d2 ∧ ∀ w < c.X.T, lines' w = lines w := by
  have hwE : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = c.X.wp := by
    rw [hrdi, hwp.2]; simp
  obtain ⟨⟨cs, gs, l', ht, hQ, hdis, hU, hst, -, -, hkept, -, hso⟩, hw, hid⟩ := h
  refine ⟨cs, gs, l', ht, hQ, hdis, ⟨fun q e1 e2 e3 e4 e5 ↦ ?_, hkept, hst, fun wp h1 h2 ↦ ?_⟩, hwE ▸ hw, (hU id).1⟩
  · by_cases hs : ∃ w < c.X.T, InRange (scratchCell (c.X.tbs w) c.X.off) scratchCellBytes q
    · obtain ⟨w, hw, hs⟩ := hs
      exact (hU id).2 w hw q hs
    · refine hso q ?_
      rintro ((hx | hx | hx | hx) | hx | hx | ⟨cl, hc, hx⟩)
      · exact e1 hx
      · change InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q at hx
        rw [hrdi] at hx; exact e2 (o := poolCounter) (by decide) (by decide) hx
      · change Counts (reg m .rdi) q at hx
        rw [hrdi] at hx
        exact hx.elim (e2 (by decide) (by decide)) (e2 (by decide) (by decide))
      · exact e4 (hwE ▸ hx)
      · exact e3 hx
      · exact hs hx
      · exact e5 (hW cl q (ht.claimOf cl hc) hx)
  · have e : wp = c.X.wp := by
      have h3 := h1.2
      have h4 := hwp.2
      rw [hrdi, h4] at h3
      exact (BitVec.eq_of_toNat_eq h3).symm
    subst e
    have h5 : WorkerIdsSet c.X.T (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8)) c.X.tbs m.dmem →
        WorkerIdsSet c.X.T (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8)) c.X.tbs d2 := hid
    rw [hwE] at h5
    exact h5 h2

/-- `LocalReal.waitMemL` without the lines. -/
theorem _root_.ProverAsm.Runtime.LocalReal.waitMem {W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {γ : Ghost}
    {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop} {stk : Nat → BitVec 64} {mem : DataMem}
    (h : LocalReal (dispOf c.rt Sd c.X.T c.X.tbs c.X.off (K.job c n) c.X.cell σc lines 0 m slot priv stop stk mem) False W Q γ d2)
    (hwp : WordAt m.dmem (c.X.p + BitVec.ofNat 64 poolWorkers) 8 c.X.wp.toNat) (hrdi : reg m .rdi = c.X.p)
    (hW : ∀ cl q, ClaimOf c.X.T n cl → W cl q → Bf q) :
    ∃ (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)) (lines' : Nat → BitVec 64 × Nat), Tiles c.X.T 0 n cs ∧ (∀ cl ∈ cs, Q cl (gs cl) d2 ∧ ∀ b ∈ gs cl, b ∈ γ.rt.live ∧ (∀ w < c.X.T, b ∉ lineTok (lines' w)) ∧
      (b ∉ σc.live ∨ ∃ w < c.X.T, b ∈ lineTok (lines w))) ∧ (∀ cl ∈ cs, ∀ cl' ∈ cs, cl ≠ cl' → ∀ b ∈ gs cl, b ∉ gs cl') ∧
      WaitMem c σc lines Bf Sd m d2 γ.rt lines' ∧ Woken c.X.T c.X.wp σc.thr m.dmem d2 := by
  obtain ⟨cs, gs, lines', h1, h2, h3, h4, h5, -⟩ := h.waitMemL hwp hrdi hW
  exact ⟨cs, gs, lines', h1, h2, h3, h4, h5⟩

/-- **From the end of the wait to the dispatch's end**: the pool closed with the workers gone (`Waited`), the memory from the
view `m` of the call changed in the callees' stack, the pool's counts, what a late worker writes, the runtime's memory and `Bf` (`keep`), and the runtime
one step on (`hstep`); the locks' release clears `IN_TASK` and frees the locks (`OpenEnd`). -/
theorem after_wait_of {code : List Directive} {k : Nat} (hp : Placed code k) {sh : MachineState} (hh : AtHeadK K k c σc lines n sh)
    (H : OpenPre K c σc lines sh.data) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true) {kr : List Reg64} (hit : itOk K kr = true)
    (hLR : K.lockRegs = []) {jt : List (Nat × Nat)} {cuts : List Nat} {pR : Reg64} {un lockO : Nat} {lk : Bool}
    (hlo : lk = true → (lockO, 8, DVal.lock) ∈ K.slots) {lvU : List Leaf}
    (hU : run code jt cuts un (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) = some lvU)
    (okU : leavesOk (unlockGood K kr) unlockBad lvU = true) (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Fixed sh.data.dmem q)
    (hF : OpenFacts K c σc lines n Sd sh.data o m) {st : MachineState}
    (hstep : RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σ' lines' m { m with dmem := st.data.dmem })
    (hk2 : KeptOff (RtMem σc c.X.T lines m.dmem) m.dmem st.data.dmem)
    (keep : ∀ {q}, ¬ scratch m (Sd + drainFrame) q → (∀ {o}, o + 8 ≤ poolBytes → o + 8 ≤ 392 → ¬ InRange (c.X.p + BitVec.ofNat 64 o) 8 q) →
      ¬ RtMem σc c.X.T lines m.dmem q → ¬ LateFree σc c.X.wp c.X.T c.X.tbs q → ¬ Bf q → st.data.dmem.get? q = m.dmem.get? q)
    (hids : WorkerIdsSet c.X.T c.X.wp c.X.tbs m.dmem → WorkerIdsSet c.X.T c.X.wp c.X.tbs st.data.dmem)
    (hwait : ∃ j, Waited c.X.p j st.data.dmem) (hwoken : Woken c.X.T c.X.wp σc.thr m.dmem st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + un)) (hrsp : reg st.data .rsp = c.base + 16#64) (hpR : reg st.data pR = c.X.p) (hdf : st.data.df = false)
    (hkn : ∀ x v, knDrain K kr x v = true → reg st.data x = v.eval c sh.data) :
    Eventually (step1 Host.exe) (OpenEnd K k c σc lines Bf sh.data st.data.dmem σ' lines') st := by
  have hI := hh.inv
  have PP := hI.pool hT
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
  have hanw := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
  have hM := hF.memV
  have hkm : Kept sh.data.dmem m.dmem := hM.keep.kept
  -- The fixed bytes and the stack are none of the runtime's memory and of the output.
  have hnRt : ∀ q, (K.Stk c q ∨ c.X.Fixed sh.data.dmem q) → ¬ RtMem σc c.X.T lines m.dmem q := by
    rintro q (hq | hq) (h | h | ⟨i, hi, h⟩)
    · exact hI.stkOwn q hq h
    · exact not_isNone_of_isSome (hkm q (hI.stkMapped q hq)) h
    · exact hI.stackX q hq (.inl (.inr (.inr ⟨i, hi, h⟩)))
    · exact (hI.own q (DispPool.shared_of_fixed hq)).1 h
    · exact not_isNone_of_isSome (hkm q (hI.mapped q (DispPool.shared_of_fixed hq))) h
    · exact hI.linesApart i hi q h hq
  have hnBf : ∀ q, (K.Stk c q ∨ c.X.Fixed sh.data.dmem q) → ¬ Bf q := fun q hq hb ↦
    hq.elim (hBf q hb).1 (hBf q hb).2
  have hmap2 : ∀ q, (K.Stk c q ∨ c.X.Fixed sh.data.dmem q) → (st.data.dmem.get? q).isSome := fun q hq ↦
    hk2 q (hnRt q hq) (hkm q (hq.elim (hI.stkMapped q) fun h ↦ hI.mapped q (DispPool.shared_of_fixed h)))
  have hPm : ∀ i < poolBytes, InRange c.X.p poolBytes (c.X.p + BitVec.ofNat 64 i) := fun i hi ↦
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have hPF : ∀ {q}, InRange c.X.p poolBytes q → c.X.Fixed sh.data.dmem q := fun hq ↦ .inl ⟨hT, hT, .inl hq⟩
  have hSP : ∀ {q}, K.Stk c q → ¬ InRange c.X.p poolBytes q := fun hq hin ↦ hI.stackX _ hq (DispPool.shared_of_fixed (hPF hin))
  have hpw : ∀ {q : BitVec 64}, ¬ InRange c.X.p poolBytes q → ∀ {o}, o + 8 ≤ poolBytes → o + 8 ≤ 392 →
      ¬ InRange (c.X.p + BitVec.ofNat 64 o) 8 q := fun hq _ ho _ hin ↦ hq (pool_word ho hin)
  have harrW : ∀ {i q}, i < c.X.T → InRange (c.X.wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
      InRange c.X.wp (workerBytes * c.X.T) q := fun {i q} hi hq ↦ by
    have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    unfold NoWrap workerBytes at hanw
    unfold InRange workerBytes at hq ⊢
    unfold workerBytes at h1
    bv_omega
  have hanp : ∀ {q}, InRange c.X.wp (workerBytes * c.X.T) q → ¬ InRange c.X.p poolBytes q := fun hq ↦
    ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers hpnw hanw hq
  have hlateP : ∀ {q}, LateFree σc c.X.wp c.X.T c.X.tbs q → ¬ InRange c.X.p poolBytes q := fun {q} hq ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · exact (H.E.ready.2.2.1 hT q hq).1
    · exact hanp (harrW hi hq)
  have hlateS : ∀ {q}, LateFree σc c.X.wp c.X.T c.X.tbs q → ¬ K.Stk c q := fun {q} hq hs ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · exact (H.late q hq).1 hs
    · exact hI.stackX q hs (.inl (.inl ⟨hT, hT, .inr (.inl (harrW hi hq))⟩))
  have hscS : ∀ {q}, scratch m (Sd + drainFrame) q → K.Stk c q := fun {q} hq ↦ hF.scr q (by unfold scratch at hq; unfold scratchRet; unfold InRange at hq ⊢; omega)
  -- The statics and the dispatcher's `WORKER_ID`.
  have hstat2 : ∀ {q : BitVec 64}, ProverX64V3Clmul.Runtime.Statics q ∨ InRange c.X.cell 8 q → st.data.dmem.get? q = sh.data.dmem.get? q := fun {q} hq ↦ by
    have hfx : c.X.Fixed sh.data.dmem q := hq.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inr h)))
    have hsh : c.X.Shared lines sh.data.dmem q := DispPool.shared_of_fixed hfx
    have hnp : ¬ PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q := fun hm ↦ hq.elim (PP.not_statics hm) fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact PP.cellApart i hi hm
    have hni : q ≠ c.X.it := fun e ↦ hq.elim (fun h ↦ hI.pub.itStatics (e ▸ h)) fun h ↦ hI.pub.itCell (e ▸ h)
    refine (keep (fun hs ↦ hI.stackX q (hscS hs) hsh) (hpw fun h ↦ hnp ⟨hT, .inl h⟩) (hnRt q (.inr hfx)) (fun hl ↦ ?_) (hnBf q (.inr hfx))).trans
      (hM.keep.shared hI hsh (fun h ↦ hnp h.2) hni)
    rcases hl with hl | ⟨i, -, hi, hl⟩
    · exact hq.elim (H.late q hl).2.2.1 (H.late q hl).2.2.2
    · exact hnp ⟨hT, .inr (.inl (harrW hi hl))⟩
  -- The pool's own words but the counts.
  have hpool2 : ∀ i < poolBytes, 392 ≤ i → st.data.dmem.get? (c.X.p + BitVec.ofNat 64 i) = m.dmem.get? (c.X.p + BitVec.ofNat 64 i) := fun i hi h392 ↦
    keep (fun hs ↦ hSP (hscS hs) (hPm i hi)) (fun ho h8 ↦ not_pool_word hpnw hi ho (.inr (by omega))) (hnRt _ (.inr (hPF (hPm i hi))))
      (fun hl ↦ hlateP hl (hPm i hi)) (hnBf _ (.inr (hPF (hPm i hi))))
  have hPW : ∀ {o n v : Nat}, 540 ≤ o ∧ o + n ≤ poolBytes → WordAt sh.data.dmem (c.X.p + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_add_ofNat]
    exact (hpool2 _ (by omega) (by omega)).trans (hM.pool _ (by omega) (by unfold PubOff; omega))
  -- The frame from region `0`'s `8`.
  have hscLow : ∀ {q}, scratch m (Sd + drainFrame) q → q.toNat < c.base.toNat + 8 := fun {q} hq ↦ by
    have h8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
    have e1 : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat = c.base.toNat + 8 - (Sd + drainFrame) := by
      rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold scratch at hq
    rw [hF.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
    omega
  have hframe2 : ∀ {q}, K.Stk c q → c.base.toNat + 8 ≤ q.toNat → st.data.dmem.get? q = m.dmem.get? q := fun {q} hs hle ↦
    keep (fun h ↦ absurd (hscLow h) (by omega)) (hpw (hSP hs)) (hnRt q (.inl hs)) (fun h ↦ hlateS h hs) (hnBf q (.inl hs))
  have hfr : ∀ {o : Nat}, 16 ≤ o → o < K.fsz → st.data.dmem.get? (c.base + BitVec.ofNat 64 o) = m.dmem.get? (c.base + BitVec.ofNat 64 o) :=
    fun h16 ho ↦ hframe2 (hf.frame_stack ho) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) := fun s hs ↦ by
    have := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at this
    omega
  have hslot : ∀ s ∈ K.slots, s.2.1 = 8 → WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by
    have hw := hM.keep.slots s hs
    rw [h8] at hw
    refine hw.of_agree fun i hi ↦ ?_
    rw [add_add_ofNat]
    exact hfr (by have := hsl8 s hs; omega) (by have := hsl8 s hs; omega)
  have hfrF : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      st.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) = sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hfree i hi ↦ by
    have hf' := hfree
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
    rw [hfr (by omega) (by omega)]
    exact frame_same hI hM.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hfree hi)
  have hitW (hR : K.itRegs = []) : WordAt st.data.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat := by
    simp only [itOk, hR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with hs | ⟨hfree, hnh⟩
    · have h' := hslot _ hs rfl
      simp only [DVal.eval] at h'
      exact h'
    · refine (((hh.itW.resolve_left hnh).resolve_left (not_mem_slots_of_free hfree)).resolve_right (· hR)).of_agree fun i hi ↦ ?_
      rw [add_add_ofNat]
      exact hfrF _ hfree i hi
  have hitR : ∀ r ∈ K.itRegs, knDrain K kr r .it = true := fun r hr ↦ by
    unfold itOk at hit
    split at hit
    · rename_i e
      rw [e] at hr
      exact absurd hr List.not_mem_nil
    · rename_i e
      rw [e] at hr
      exact List.all_eq_true.mp hit r hr
  have hGS : ∀ i < 8, ProverX64V3Clmul.Runtime.Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hnp : NoPanic st.data.dmem := PP.pool.2.2.2.2.2.2.2.2.2.2.2.2.of_agree fun i hi ↦ hstat2 (.inl (hGS i hi))
  have J := PoolIdle.of_pre PP
  have z5 : ∀ {d : DataMem} {a : BitVec 64}, WordAt d a 5 0 → WordAt d a 4 0 ∧ WordAt d (a + BitVec.ofNat 64 4) 1 0 := fun {d a} h ↦
    ⟨ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi ↦ ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp h i (by omega),
      ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi ↦ by
        rw [add_add_ofNat]; exact ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp h (4 + i) (by omega)⟩
  have hl2 : WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 poolDispatchLock) 4 1 := hM.lock.of_agree fun i hi ↦ by
    have e : poolDispatchLock = 536 := rfl
    have hpb : poolBytes = 640 := rfl
    rw [add_add_ofNat]; exact hpool2 _ (by omega) (by omega)
  have hpois : WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 (poolDispatchLock + 4)) 1 0 := hPW (by decide) (by
    have := (z5 J.lock).2; rwa [add_add_ofNat] at this)
  have hpl : WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 poolPanicLock) 4 0 := hPW (by decide) (z5 J.panicLock).1
  have hpp : WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 (poolPanicLock + 4)) 1 0 := hPW (by decide) (by
    have := (z5 J.panicLock).2; rwa [add_add_ofNat] at this)
  have hpay : WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 poolPanicPayload) 8 0 := hPW (by decide) J.payload
  have hS0 : ∀ q, InRange c.base K.fsz q → ¬ c.X.Shared lines sh.data.dmem q := fun q hq ↦ hI.stackX q (hf.frame_stk hq)
  have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by omega) (by decide) fun i hi hin ↦ by
    obtain rfl : i = 0 := by omega
    rw [ProverX64V3Clmul.Trace.add_ofNat_zero] at hin
    exact hS0 _ hin (shared_it rfl)
  have h02 : Apart c.base K.fsz c.X.p poolBytes := apart_of_not_inRange (by omega) (by decide)
    fun i hi hin ↦ hS0 _ hin (.inl (.inl ⟨hT, hT, .inl (hPm i hi)⟩))
  have h03 : Apart c.base K.fsz (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange (by omega) (by decide) fun i hi hin ↦
    hS0 _ hin (.inr (.inl (hGS i hi)))
  have h12 : Apart c.X.it 1 c.X.p poolBytes := apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ PP.itApart (by
    rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]; exact ⟨hT, .inl (hPm i hi)⟩)
  have h13 : Apart c.X.it 1 (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hI.pub.itStatics (by
    rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]; exact hGS i hi)
  have h23 : Apart c.X.p poolBytes (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
    PP.not_statics ⟨hT, .inl hin⟩ (hGS i hi)
  have hwf : (unEnv K c c.X.p st.data).WFRo := (Env.wf_of (env := unEnv K c c.X.p st.data)
    ⟨⟨fun i hi ↦ hmap2 _ (.inl (hf.frame_stack hi)), hf.frame_nw⟩,
      ⟨fun i hi ↦ hmap2 _ (.inr (.inr (.inl (inRange_lt hi)))), by unfold NoWrap; have := c.X.it.isLt; omega⟩,
      ⟨fun i hi ↦ hmap2 _ (.inr (hPF (hPm i hi))), hpnw⟩, ⟨hnp.1, hI.pub.panicNw⟩, trivial⟩ (by
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
      · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl | rfl
        · exact h01
        · exact h02
        · exact h03
      · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · exact h12
        · exact h13
      · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        subst he'; exact h23)).toWFRo
  refine (unlock_step hp hU okU hwf hpc hrsp hpR hitW (fun r hr ↦ hkn r .it (hitR r hr)) (fun hl ↦ by
      have h' := hslot _ (hlo hl) rfl
      simp only [DVal.eval] at h'
      exact h') (fun r hr ↦ absurd hr (by rw [hLR]; exact List.not_mem_nil)) hl2 hpl hpp hpay hnp hkn hslot hfrF).mono
    fun st' ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ ↦ ?_
  obtain ⟨hrt2, htls2, hnl2, -, hown2, -, hthr2⟩ := id hstep
  have hL := hF.sinceV
  -- The workers' array and numbers.
  have hitA : ∀ {q}, PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q → q ≠ c.X.it := fun hq e ↦ PP.itApart (e ▸ hq)
  have harr' : ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    e7 q (hitA ⟨hT, .inr (.inl hq)⟩) (hanp hq)
  have hentry0 : ∀ q, InRange c.X.wp workerBytes q → st'.data.dmem.get? q = sh.data.dmem.get? q := fun q hq ↦ by
    have ha : InRange c.X.wp (workerBytes * c.X.T) q := by
      have := Nat.mul_le_mul_left workerBytes hT
      unfold InRange workerBytes at hq ⊢
      unfold workerBytes at this
      omega
    have hfx : c.X.Fixed sh.data.dmem q := .inl ⟨hT, hT, .inr (.inl ha)⟩
    refine (harr' q ha).trans ((keep (fun hs ↦ hI.stackX q (hscS hs) (DispPool.shared_of_fixed hfx)) (hpw (hanp ha)) (hnRt q (.inr hfx)) ?_
      (hnBf q (.inr hfx))).trans (hM.arr q ha))
    rintro (hl | ⟨i, h0, hi, hl⟩)
    · exact (H.E.ready.2.2.1 hT q hl).2.1 ha
    · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hanw
      unfold InRange workerBytes at hq hl
      unfold workerBytes at h1
      bv_omega
  have hwkn : Woken c.X.T c.X.wp σc.thr sh.data.dmem st'.data.dmem :=
    ((Woken.of_kept hM.arr).trans hwoken).trans (Woken.of_kept harr')
  have hwp := ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool
  have hPW' : ∀ {o n v : Nat}, o + n ≤ poolBytes ∧ (o + n ≤ 536 ∨ 540 ≤ o ∧ o + n ≤ 544 ∨ 548 ≤ o ∧ o + n ≤ 552 ∨ 560 ≤ o) →
      WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 o) n v → WordAt st'.data.dmem (c.X.p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_add_ofNat]
    exact e8 _ (by omega) (by omega)
  have ids : WorkerIdsSet c.X.T c.X.wp σc.tls sh.data.dmem → WorkerIdsSet c.X.T c.X.wp σc.tls st'.data.dmem := fun hw ↦ by
    have e : ∀ i < c.X.T, σc.tls i = c.X.tbs i := fun i hi ↦ (hI.tls i hi).2.2.2.2.1
    have hw1 := (hL.ids hw).congr_tbs e
    have hw2 := hids hw1
    refine (hw2.of_same (fun _ q hq ↦ harr' q hq) fun q hq ↦ ?_).congr_tbs fun i hi ↦ (e i hi).symm
    obtain ⟨i, h0, hi, hx⟩ := hq
    have ho := H.ids q ⟨i, h0, hi, by rw [e i hi]; exact hx⟩
    exact e7 q ho.2.1 fun hin ↦ ho.2.2 ⟨hT, .inl hin⟩
  have hkept : KeptOff (RtMem σc c.X.T lines sh.data.dmem) sh.data.dmem st'.data.dmem := fun q hn hq ↦
    e5 q (hk2 q (fun h ↦ hn (h.imp_right (·.imp_left (isNone_of_kept hkm)))) (hkm q hq))
  have hjoinF : ∀ {q}, (q = c.X.it ∨ InRange c.X.p poolBytes q) → c.X.Fixed sh.data.dmem q := fun hq ↦
    hq.elim (fun e ↦ .inr (.inl (by rw [e]; exact inRange_self _))) hPF
  have hjs : SameOutside st.data.dmem st'.data.dmem fun q ↦ q = c.X.it ∨ InRange c.X.p poolBytes q := fun q hq ↦
    e7 q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h)
  refine ⟨e1, e2, e3.trans hdf, e4, hkept, fun q hq ↦ ?_, fun q h1 h2 ↦ e7 q h1 h2, e6, ?_, ?_, ?_, ?_⟩
  · -- what changed
    have hnit : q ≠ c.X.it := fun h ↦ hq (.inl (.inl h))
    have hnpm : ¬ PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q := fun h ↦ hq (.inl (.inr (.inr (.inr (.inl ⟨hT, h⟩)))))
    have hnpb : ¬ InRange c.X.p poolBytes q := fun h ↦ hnpm ⟨hT, .inl h⟩
    have hnlo : ¬ InRange c.lo (c.S - 8) q := fun h ↦ hq (.inl (.inr (.inr (.inr (.inr h)))))
    have hnb16 : ¬ InRange c.base 16 q := fun h ↦ hq (.inl (.inr (.inl h)))
    refine (e7 q hnit hnpb).trans ((keep (fun hs ↦ ?_) (hpw hnpb) (fun h ↦ hq (.inr (.inr (.inr (h.imp_right (·.imp_left (isNone_of_kept hkm)))))))
      (fun h ↦ hq (.inr (.inr (.inl h)))) fun h ↦ hq (.inr (.inl h))).trans ?_)
    · have h1 := hf.stk_iff.mp (hscS hs)
      have h2 := hscLow hs
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hnlo hnb16
      omega
    · by_cases hin : InRange c.base K.fsz q
      · exact hM.keep.frame q (fun h ↦ hq (.inl h)) hin
      · exact hM.keep.same q fun h ↦ h.elim hnit fun h ↦ h.elim hin fun h ↦ h.elim (fun h ↦ hnpm h.2) hnlo
  · -- the pool's contract's account
    refine ⟨fun q hn hq ↦ hkept q (fun h ↦ hn (.inl h)) hq, fun q hq ↦ hL.loose (.inl (hown2 q hq)),
      fun w hw q hq ↦ hL.loose (.inl (hnl2 w hw q hq)), hthr2, wordOf_congr fun i hi ↦ ?_, fun i hi ho ↦ hwkn.started hentry0 hi ho, ids⟩
    have hw : poolWorkers = 576 := rfl
    have hpb : poolBytes = 640 := rfl
    rw [add_add_ofNat]
    exact (e8 _ (by omega) (by omega)).trans ((hpool2 _ (by omega) (by omega)).trans (hM.pool _ (by omega) (by unfold PubOff; omega)))
  · -- the pool idle again
    have j5 : ∀ {o : Nat}, WordAt st'.data.dmem (c.X.p + BitVec.ofNat 64 o) 4 0 → WordAt st'.data.dmem (c.X.p + BitVec.ofNat 64 (o + 4)) 1 0 →
        WordAt st'.data.dmem (c.X.p + BitVec.ofNat 64 o) 5 0 := fun h1 h2 ↦
      ProverX64V3Clmul.Runtime.WordAt.zero_append h1 (by rw [add_add_ofNat]; exact h2)
    obtain ⟨j, hj, -⟩ := hwait
    exact ⟨j5 e9 (hPW' (by decide) hpois), j5 e10 (hPW' (by decide) hpp), e11, ⟨_, Nat.le_add_right _ _, hPW' (by decide) hj⟩,
      hPW' (by decide) (hPW (by decide) hwp.1), hPW' (by decide) (hPW (by decide) hwp.2)⟩
  · -- the scratches
    refine tls_of_same htls2 e5 hjs fun i hi q hq h ↦ ?_
    have ho := H.cells i hi q hq
    exact h.elim ho.2.1 fun hin ↦ ho.2.2 ⟨hT, .inl hin⟩
  · -- the runtime
    refine ProverX64V3Clmul.Runtime.RtAt.of_same hrt2 e5 hjs (fun q hq ho ↦ hnRt q (.inr (hjoinF hq)) (hown2 q ho)) fun l hl i hi hq ↦ ?_
    exact hI.got (hq.imp_right fun h ↦ ⟨hT, hT, .inl h⟩) l hl i hi (inRange_self _)

/-- **From the end of the wait to the dispatch's end**: the pool closed with the workers gone (`Waited`), the memory as `DrainEnd` and `Woken` say;
the locks' release clears `IN_TASK` and frees the locks (`OpenEnd`). -/
theorem after_waitMem {code : List Directive} {k : Nat} (hp : Placed code k) {sh : MachineState} (hh : AtHeadK K k c σc lines n sh)
    (H : OpenPre K c σc lines sh.data) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true) {kr : List Reg64} (hit : itOk K kr = true)
    (_hR : K.itRegs = []) (hLR : K.lockRegs = []) {jt : List (Nat × Nat)} {cuts : List Nat} {pR : Reg64} {un lockO : Nat} {lk : Bool}
    (hlo : lk = true → (lockO, 8, DVal.lock) ∈ K.slots) {lvU : List Leaf}
    (hU : run code jt cuts un (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) = some lvU)
    (okU : leavesOk (unlockGood K kr) unlockBad lvU = true) (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    (hF : OpenFacts K c σc lines n Sd sh.data o m) {st : MachineState}
    (hend : WaitMem c σc lines Bf Sd m st.data.dmem σ' lines')
    (hwait : ∃ j, Waited c.X.p j st.data.dmem) (hwoken : Woken c.X.T c.X.wp σc.thr m.dmem st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + un)) (hrsp : reg st.data .rsp = c.base + 16#64) (hpR : reg st.data pR = c.X.p) (hdf : st.data.df = false)
    (hkn : ∀ x v, knDrain K kr x v = true → reg st.data x = v.eval c sh.data) :
    Eventually (step1 Host.exe) (OpenEnd K k c σc lines Bf sh.data st.data.dmem σ' lines') st :=
  after_wait_of hp hh H hT hsl hit hLR hlo hU okU hSd (fun q hq ↦ ⟨(hBf q hq).1, fun h ↦ (hBf q hq).2 (DispPool.shared_of_fixed h)⟩) hF hend.step hend.kept (fun {q} ↦ hend.keep q)
    (hend.ids c.X.wp (by
      have PP := hh.inv.pool hT
      rw [hF.rdi]
      refine (ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool).1.of_agree fun i hi ↦ ?_
      have hw : poolWorkers = 576 := rfl
      have hpb : poolBytes = 640 := rfl
      rw [add_add_ofNat]
      exact hF.memV.pool _ (by omega) (by unfold PubOff; omega))) hwait hwoken hpc hrsp hpR hdf hkn

/-- **`after_waitMem` for claims that keep no block**: the pool closed with the workers gone (`Waited`), the memory as `DrainEnd` and `Woken` say;
the locks' release clears `IN_TASK` and frees the locks (`OpenEnd`). -/
theorem after_wait {code : List Directive} {k : Nat} (hp : Placed code k) {sh : MachineState} (hh : AtHeadK K k c σc lines n sh)
    (H : OpenPre K c σc lines sh.data) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true) {kr : List Reg64} (hit : itOk K kr = true)
    (hR : K.itRegs = []) (hLR : K.lockRegs = []) {jt : List (Nat × Nat)} {cuts : List Nat} {pR : Reg64} {un lockO : Nat} {lk : Bool}
    (hlo : lk = true → (lockO, 8, DVal.lock) ∈ K.slots) {lvU : List Leaf}
    (hU : run code jt cuts un (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) = some lvU)
    (okU : leavesOk (unlockGood K kr) unlockBad lvU = true) (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q) (heff : ∀ cl d, SameOutside d (eff cl d) Bf)
    (hF : OpenFacts K c σc lines n Sd sh.data o m) {st : MachineState}
    (hend : DrainEnd Sd c.X.T (K.job c n) 0 eff (LateFree σc c.X.wp c.X.T c.X.tbs) c.rt σc c.X.tbs c.X.off lines m
      { m with dmem := st.data.dmem } σ' lines')
    (hwait : ∃ j, Waited c.X.p j st.data.dmem) (hwoken : Woken c.X.T c.X.wp σc.thr m.dmem st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + un)) (hrsp : reg st.data .rsp = c.base + 16#64) (hpR : reg st.data pR = c.X.p) (hdf : st.data.df = false)
    (hkn : ∀ x v, knDrain K kr x v = true → reg st.data x = v.eval c sh.data) :
    Eventually (step1 Host.exe) (OpenEnd K k c σc lines Bf sh.data st.data.dmem σ' lines') st :=
  after_waitMem hp hh H hT hsl hit hR hLR hlo hU okU hSd hBf hF (hend.waitMem hF.rdi heff) hwait hwoken hpc hrsp hpR hdf hkn

end

#guard_axioms openFacts
#guard_axioms after_wait_of
#guard_axioms after_waitMem
#guard_axioms after_wait
#guard_axioms ProverAsm.Runtime.LocalReal.waitMem

end

end ProverX64V3Clmul.DispKit
