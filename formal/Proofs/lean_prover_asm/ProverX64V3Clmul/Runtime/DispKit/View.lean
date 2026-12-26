module

public import ProverX64V3Clmul.Runtime.DispKit.Open
public import ProverAsm.Runtime.Placed
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# Inline pool dispatches: `drain`'s entry as the pool's contract asks for it (x86-64)

`DrainSpecMachine` relates the state `o` at the opening store to a memory `m` that is NOT a memory of the run: the memory at
`drain`'s call as this thread alone would make it (`QuietOpen.same`). This module makes such an `m` from `o` (`exists_view`):
`o`'s memory with `entry` open, the generation one higher and `drain`'s return address in the frame; RSP and RDI as at the call.
No code runs from `o` to `m`, and nothing here says that it does.

`viewEntry` gives all premises of the contract about `m` that no job and no window needs: `DrainPre`, `EntryAt` (so `PoolThere`),
`SlotsOk`. They come from the head's facts: the kit's `HeadInv`, and `HeadThere`, what the contract asks about the threads besides.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubBytes Statics poolMem_congr_of)

@[expose] public section

/-- **What the pool's contract asks at the head besides `HeadInv`**, with two threads or more: the pool's blocks live and its threads
ready to start (`PoolLive`, `StartReady`, their TLS blocks known); what the threads write or read when they start off the pool, the
runtime, the scratches and the call's stack; the scratches' cells off the statics and the stack; and the `call` slot of the job's vtable. -/
structure HeadThere [Kraken.Labels] (K : DispSite) (c : DispCtx) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (d : MachineData) : Prop where
  live : PoolLive σ c.X.p c.X.wp c.X.T d.dmem
  start : StartReady σ c.X.T c.X.tbs d.dmem
  tls0 : ∀ i, 0 < i → i < c.X.T → σ.tls i ≠ 0
  late : LateOff σ c.X.p c.X.wp c.X.T c.X.tbs c.X.cell
  cellsGot : CellsGot c.X.T c.X.tbs c.X.off
  cell0 : c.X.cell = c.X.tbs 0 + addrOf workerIdDtpoffLabel
  thr : ∀ q, LateMem σ c.X.T c.X.tbs q ∨ ThreadRo q →
    OffRt σ c.X.T c.X.tbs c.X.off lines q ∧ ¬ K.Stk c q ∧ q ≠ c.X.it
  ro : ∀ q, ThreadRo q → ¬ PoolMem c.X.p c.X.wp c.X.T d.dmem q ∧ ¬ LateMem σ c.X.T c.X.tbs q
  cells : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
    ¬ Statics q ∧ ¬ K.Stk c q ∧ q ≠ c.X.it
  vt : ∀ q, InRange (addrOf K.vt + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ σ.own q ∧ (∀ i < c.X.T, ¬ InScratch (scratchCell (c.X.tbs i) c.X.off) (lines i) q) ∧ ¬ LateMem σ c.X.T c.X.tbs q

/-- **`m` is `drain`'s entry as the site alone would make it from the opening state `o`**: `drain`'s registers; the return address
`back`; `entry` open; the generation one higher; all else `o`'s. -/
structure ViewOf (c : DispCtx) (back : Int64) (o m : MachineData) : Prop where
  rsp : rspOf m = c.base + 8#64
  rdi : reg m .rdi = c.X.p
  df : m.df = o.df
  ret : WordAt m.dmem (c.base + 8#64) 8 back.toBitVec.toNat
  entry : WordAt m.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 0
  gen : WordAt m.dmem c.X.p 8 (BitVec.ofNat 64 (wordOf o.dmem c.X.p 8) + 1#64).toNat
  kept : Kept o.dmem m.dmem
  same : ∀ q, ¬ InRange (c.base + 8#64) 8 q → ¬ InRange c.X.p 8 q → ¬ InRange (c.X.p + BitVec.ofNat 64 poolEntry) 8 q →
    m.dmem.get? q = o.dmem.get? q

end

public section

/-- A memory with one word written. -/
theorem exists_word (d : DataMem) (a v : BitVec 64) :
    ∃ d' : DataMem, WordAt d' a 8 v.toNat ∧ Kept d d' ∧ ∀ q, ¬ InRange a 8 q → d'.get? q = d.get? q := by
  refine ⟨writeBytes d a (fun i ↦ UInt8.ofNat (v.toNat / 256 ^ i)) 8, wordAt_of_digits ?_ fun i hi ↦ ?_,
    kept_writeBytes _ _ _ _, fun q hq ↦ ?_⟩
  · have := v.isLt
    omega
  · have e : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
    rw [get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left hi]
  · rw [get?_writeBytes _ _ _ _ _ (by decide)]
    exact ite_eq_right hq

/-- **The view exists**, for a `Pool` off the frame's return slot. -/
theorem exists_view (c : DispCtx) (back : Int64) (o : MachineData)
    (h : ∀ q, InRange (c.base + 8#64) 8 q → ¬ InRange c.X.p poolBytes q) (hnw : NoWrap c.X.p poolBytes) :
    ∃ m, ViewOf c back o m := by
  obtain ⟨d1, w1, k1, s1⟩ := exists_word o.dmem c.X.p (BitVec.ofNat 64 (wordOf o.dmem c.X.p 8) + 1#64)
  obtain ⟨d2, w2, k2, s2⟩ := exists_word d1 (c.X.p + BitVec.ofNat 64 poolEntry) 0
  obtain ⟨d3, w3, k3, s3⟩ := exists_word d2 (c.base + 8#64) back.toBitVec
  have nr : ∀ {q}, InRange c.X.p poolBytes q → ¬ InRange (c.base + 8#64) 8 q := fun hq h' ↦ h _ h' hq
  refine ⟨{ o with regs := (o.regs.set64 .rsp (c.base + 8#64)).set64 .rdi c.X.p, dmem := d3 }, ?_, ?_, rfl, w3, ?_, ?_,
    fun q hq ↦ k3 q (k2 q (k1 q hq)), fun q h1 h2 h3 ↦ (s3 q h1).trans ((s2 q h3).trans (s1 q h2))⟩
  · show ((o.regs.set64 .rsp (c.base + 8#64)).set64 .rdi c.X.p).get64 .rsp = _
    rw [NativeRustcX64.Sym.get64_set64_ne _ _ (by decide), NativeRustcX64.Sym.get64_set64_self]
  · show ((o.regs.set64 .rsp (c.base + 8#64)).set64 .rdi c.X.p).get64 .rdi = _
    rw [NativeRustcX64.Sym.get64_set64_self]
  · refine WordAt.of_agree w2 fun i hi ↦ s3 _ (nr ?_)
    rw [add_add_ofNat]
    exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolEntry poolBytes; omega)
  · refine WordAt.of_agree w1 fun i hi ↦ (s3 _ (nr ?_)).trans (s2 _ fun h' ↦ ?_)
    · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolBytes; omega)
    · unfold NoWrap poolBytes at hnw
      unfold InRange poolEntry at h'
      bv_omega

section
variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {n : Nat}
  {sh : MachineState}

/-- A byte of a live block is neither the runtime's nor a GOT slot's nor in a scratch cell, and is data memory. -/
theorem live_off (hI : HeadInv K c σ lines sh.data) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : ¬ σ.own q ∧ GotApart q 1 ∧ (sh.data.dmem.get? q).isSome ∧
      ∀ i < c.X.T, ¬ InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q := by
  have hrt := hI.rt
  refine ⟨fun ho ↦ ?_, fun l hl i hi hin ↦ hrt.2.2.2.1 b hb l hl i hi ?_, live_mapped hrt hb hq, fun i hi h ↦
    (hI.tls i hi).2.2.2.2.2.2 q (.inl h) b hb hq⟩
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hrt.2.1.1 b hb j hj ho
  · have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
    exact e ▸ hq

/-- The pool's memory is in its live blocks. -/
theorem poolMem_live (H : HeadThere K c σ lines sh.data) {q : BitVec 64}
    (hq : PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q) : ∃ b ∈ σ.live, InRange b.1 b.2 q := by
  obtain ⟨h2, h | h | ⟨i, hi, hw, h⟩⟩ := hq
  · exact ⟨_, H.live.1, h⟩
  · exact ⟨_, H.live.2.1, h⟩
  · exact ⟨_, (H.live.2.2.1 i hi hw).1, prk_rec h⟩

/-- **The pool's memory** is off the runtime's memory, the scratches and the call's stack, and data memory. -/
theorem poolMem_off (H : HeadThere K c σ lines sh.data) (hI : HeadInv K c σ lines sh.data) {q : BitVec 64}
    (hq : PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q) :
    OffRt σ c.X.T c.X.tbs c.X.off lines q ∧ ¬ K.Stk c q ∧ (sh.data.dmem.get? q).isSome := by
  obtain ⟨b, hb, hin⟩ := poolMem_live H hq
  obtain ⟨h1, h2, h3, h4⟩ := live_off hI hb hin
  exact ⟨⟨h1, h2, fun i hi h ↦ h.elim (h4 i hi) fun h ↦ hI.linesApart i hi q h (.inl ⟨hq.1, hq⟩)⟩,
    fun hs ↦ hI.stackX q hs (.inl (.inl ⟨hq.1, hq⟩)), h3⟩

/-- **The statics and the running thread's `WORKER_ID`**, likewise. -/
theorem stat_off (H : HeadThere K c σ lines sh.data) (hI : HeadInv K c σ lines sh.data) (h1 : 0 < c.X.T) {q : BitVec 64}
    (hq : Statics q ∨ InRange c.X.cell 8 q) :
    OffRt σ c.X.T c.X.tbs c.X.off lines q ∧ ¬ K.Stk c q ∧ (sh.data.dmem.get? q).isSome := by
  have hsh : c.X.Shared lines sh.data.dmem q := .inr (hq.imp id .inr)
  have hc : ∀ i < c.X.T, ¬ InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q := fun i hi h ↦ by
    rcases hq with hq | hq
    · exact (H.cells i hi q h).1 hq
    · rw [H.cell0] at hq
      exact ((hI.tls 0 h1).2.2.2.2.2.1 q (.inl hq)).2.2 i hi h
  exact ⟨⟨(hI.own q hsh).1, (hI.own q hsh).2 hc, fun i hi h ↦
    h.elim (hc i hi) fun h ↦ hI.linesApart i hi q h (.inr (.inr (hq.imp id .inr)))⟩, fun hs ↦ hI.stackX q hs hsh, hI.mapped q hsh⟩

/-- **What the threads write or read when they start**, likewise. -/
theorem thr_off (H : HeadThere K c σ lines sh.data) (hI : HeadInv K c σ lines sh.data) (hT : 2 ≤ c.X.T) {q : BitVec 64}
    (hq : LateMem σ c.X.T c.X.tbs q ∨ ThreadRo q) :
    OffRt σ c.X.T c.X.tbs c.X.off lines q ∧ ¬ K.Stk c q ∧ (sh.data.dmem.get? q).isSome := by
  refine ⟨(H.thr q hq).1, (H.thr q hq).2.1, ?_⟩
  rcases hq with (hq | ⟨i, h0, hi, hq⟩) | hq
  · exact (H.start hT).1 q (.inl hq)
  · exact ((hI.tls i hi).2.2.2.2.2.1 q (.inl hq)).1
  · exact (H.start hT).1 q (.inr hq)

/-- **The call's stack**, likewise off the runtime's memory and the scratches. -/
theorem stk_off (H : HeadThere K c σ lines sh.data) (hI : HeadInv K c σ lines sh.data) {q : BitVec 64} (hq : K.Stk c q) :
    OffRt σ c.X.T c.X.tbs c.X.off lines q ∧ (sh.data.dmem.get? q).isSome := by
  refine ⟨⟨hI.stkOwn q hq, fun l hl i hi hin ↦ ?_, fun i hi h ↦ h.elim (fun h ↦ (H.cells i hi q h).2.1 hq) fun h ↦
    hI.stackX q hq (.inl (.inr (.inr ⟨i, hi, h⟩)))⟩, hI.stkMapped q hq⟩
  have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
  exact hI.stkGot l hl i hi (e ▸ hq)

/-- A worker's `WORKER_ID`: the running thread's `cell`, or what a thread writes when it starts. -/
theorem id_cases (H : HeadThere K c σ lines sh.data) {w : Nat} (hw : w < c.X.T) {q : BitVec 64}
    (hq : InRange (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 q) :
    (w = 0 ∧ InRange c.X.cell 8 q) ∨ (0 < w ∧ LateMem σ c.X.T c.X.tbs q) := by
  rcases Nat.eq_zero_or_pos w with rfl | h0
  · exact .inl ⟨rfl, H.cell0 ▸ hq⟩
  · exact .inr ⟨h0, .inr ⟨w, h0, hw, hq⟩⟩

/-- **Memory at the view**: off the call's stack, the pool's memory and `IN_TASK` it is the head's. -/
theorem ViewOf.old {pR : Reg64} {kr : List Reg64} {op : Nat} {v : Reg64 → BitVec 64} {back : Int64} {o : MachineState}
    {m : MachineData} (hI : HeadInv K c σ lines sh.data) (ho : AtOpenK K k c pR kr op n sh.data v o) (hv : ViewOf c back o.data m)
    {q : BitVec 64} (h1 : ¬ K.Stk c q) (h2 : ¬ PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q) (h3 : q ≠ c.X.it) :
    m.dmem.get? q = sh.data.dmem.get? q := by
  have hf := hI.fr
  have := hf.top; have := hf.f16
  have nw := (ProverX64V3Clmul.Runtime.PoolAt.bytes (hI.pool ho.T2).pool).2
  have pin : ∀ {a}, a + 8 ≤ poolBytes → ¬ InRange (c.X.p + BitVec.ofNat 64 a) 8 q := fun ha h ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    rw [add_add_ofNat] at h2
    exact h2 ⟨ho.T2, .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))⟩
  refine (hv.same q (fun h ↦ h1 (hf.frame_stk ?_)) (fun h ↦ pin (a := 0) (by decide) (by simpa using h)) (pin (by decide))).trans
    (ho.mem.keep.same q ?_)
  · unfold InRange at h ⊢
    bv_omega
  · rintro (h | h | h | h)
    · exact h3 h
    · exact h1 (hf.frame_stk h)
    · exact h2 h.2
    · exact h1 (hf.out_stack h).1

omit [Host] in
/-- The `Pool`'s bytes at the view are `o`'s but `entry` and the generation. -/
theorem ViewOf.pool [Kraken.Labels] {back : Int64} {o m : MachineData} (hv : ViewOf c back o m)
    (hr : ∀ q, InRange (c.base + 8#64) 8 q → ¬ InRange c.X.p poolBytes q) (hnw : NoWrap c.X.p poolBytes)
    {i : Nat} (hi : i < poolBytes) (h8 : 8 ≤ i) (h : i < 256 ∨ 264 ≤ i) :
    m.dmem.get? (c.X.p + BitVec.ofNat 64 i) = o.dmem.get? (c.X.p + BitVec.ofNat 64 i) := by
  have hin : InRange c.X.p poolBytes (c.X.p + BitVec.ofNat 64 i) := ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  refine hv.same _ (fun h' ↦ hr _ h' hin) (fun h' ↦ ?_) fun h' ↦ ?_
  · unfold InRange at h'
    bv_omega
  · unfold InRange poolEntry at h'
    bv_omega

/-- The workers' array at the view is the head's. -/
theorem ViewOf.arr {pR : Reg64} {kr : List Reg64} {op : Nat} {v : Reg64 → BitVec 64} {back : Int64} {o : MachineState}
    {m : MachineData} (hI : HeadInv K c σ lines sh.data) (ho : AtOpenK K k c pR kr op n sh.data v o) (hv : ViewOf c back o.data m)
    {q : BitVec 64} (hq : InRange c.X.wp (workerBytes * c.X.T) q) : m.dmem.get? q = sh.data.dmem.get? q := by
  have PP := hI.pool ho.T2
  have hf := hI.fr
  have := hf.top; have := hf.f16
  have hnp : ¬ InRange c.X.p poolBytes q := fun hin ↦
    ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
      (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hq hin
  have pin : ∀ {a}, a + 8 ≤ poolBytes → ¬ InRange (c.X.p + BitVec.ofNat 64 a) 8 q := fun ha h ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    rw [add_add_ofNat] at hnp
    exact hnp (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))
  refine (hv.same q (fun h ↦ ?_) (fun h ↦ pin (a := 0) (by decide) (by simpa using h)) (pin (by decide))).trans (ho.mem.arr q hq)
  refine hI.stackX q (hf.frame_stk ?_) (.inl (.inl ⟨ho.T2, ho.T2, .inr (.inl hq)⟩))
  unfold InRange at h ⊢
  bv_omega

/-- What is data memory at the head is so at the view. -/
theorem ViewOf.mapped {pR : Reg64} {kr : List Reg64} {op : Nat} {v : Reg64 → BitVec 64} {back : Int64} {o : MachineState}
    {m : MachineData} (ho : AtOpenK K k c pR kr op n sh.data v o) (hv : ViewOf c back o.data m) {q : BitVec 64}
    (hq : (sh.data.dmem.get? q).isSome) : (m.dmem.get? q).isSome := hv.kept q (ho.mem.keep.kept q hq)

/-- **`drain`'s precondition at the view.** -/
theorem viewPre {pR : Reg64} {kr : List Reg64} {op : Nat} {v : Reg64 → BitVec 64} {back : Int64} {o : MachineState}
    {m : MachineData} (hI : HeadInv K c σ lines sh.data) (ho : AtOpenK K k c pR kr op n sh.data v o) (hv : ViewOf c back o.data m)
    (hdata : dataOk K = true) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) :
    DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ WordAt m.dmem (c.X.p + BitVec.ofNat 64 ProverAsm.Runtime.poolExited) 8 0 := by
  have hf := hI.fr
  have PP := hI.pool ho.T2
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8; have := hf.al
  have nw := (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hr : ∀ q, InRange (c.base + 8#64) 8 q → ¬ InRange c.X.p poolBytes q := fun q h h' ↦ by
    refine hI.stackX q (hf.frame_stk ?_) (.inl (.inl ⟨ho.T2, ho.T2, .inl h'⟩))
    unfold InRange at h ⊢
    bv_omega
  have hP : ∀ {a v : Nat}, a + 8 ≤ poolBytes → 8 ≤ a → a + 8 ≤ 256 ∨ 264 ≤ a →
      WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 a) 8 v → WordAt m.dmem (c.X.p + BitVec.ofNat 64 a) 8 v :=
    fun h1 h2 h3 hw ↦ hw.of_agree fun i hi ↦ by
      rw [add_add_ofNat]
      exact hv.pool hr nw (by omega) (by omega) (by omega)
  have hstat : ∀ q, Statics q ∨ InRange c.X.cell 8 q → m.dmem.get? q = sh.data.dmem.get? q := fun q hq ↦ by
    have hsh : c.X.Shared lines sh.data.dmem q := .inr (hq.imp id .inr)
    refine hv.old hI ho (fun hs ↦ hI.stackX q hs hsh) (fun hp ↦ ?_) fun e ↦ ?_
    · rcases hq with hq | hq
      · exact PP.not_statics hp hq
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        exact PP.cellApart i hi hp
    · subst e
      exact hq.elim hI.pub.itStatics hI.pub.itCell
  refine ⟨⟨stackOk_of hf hv.rsp hSd fun q hq ↦ hv.mapped ho (hI.stkMapped q hq), ?_, ?_, ?_, ?_, ?_, ?_, hI.pub.w0,
    hv.df.trans ho.df⟩, hP (by decide) (by decide) (.inr (by decide)) ho.mem.exited⟩
  · rw [hv.rsp, hbase]; omega
  · exact ProverX64V3Clmul.Runtime.TopologyAt.of_agree hI.pub.topo fun i hi ↦
      hstat _ (.inl (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)))
  · show NoWrap (reg m .rdi) poolBytes
    rw [hv.rdi]; exact nw
  · show WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 0
    rw [hv.rdi]; exact hP (by decide) (by decide) (.inl (by decide)) ho.mem.counter
  · show JobAt (reg m .rdi) (K.job c n) m.dmem
    rw [hv.rdi]
    refine ⟨fun h0 ↦ ?_, hP (by decide) (by decide) (.inr (by decide)) ho.mem.data,
      hP (by decide) (by decide) (.inr (by decide)) ho.mem.vt, hP (by decide) (by decide) (.inr (by decide)) ho.mem.tasks,
      hI.vt.1.1.of_agree fun i hi ↦ ?_, hI.vt.1.2⟩
    · simp only [dataOk, decide_eq_true_eq] at hdata
      have := congrArg BitVec.toNat h0
      rw [show (K.job c n).data = c.base + BitVec.ofNat 64 K.data from rfl, toNat_add_ofNat _ _ (by omega)] at this
      simp at this
      omega
    · have hrd := hI.vt.2 i hi
      exact hv.old hI ho hrd.1 (fun hp ↦ hrd.2 (.inl (.inl ⟨ho.T2, hp⟩))) fun e ↦ hrd.2 (shared_it e)
  · exact hI.pub.cellW.of_agree fun i hi ↦ hstat _ (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))

/-- **The view's facts for the machine**, for every job of this site and every place of the claims' stacks: `EntryAt`, and `SlotsOk` for the slots
`slot` and `priv` of the site's own, in the frame above the calls' slot. -/
theorem viewEntry {pR : Reg64} {kr : List Reg64} {op : Nat} {v : Reg64 → BitVec 64} {back : Int64} {o : MachineState}
    {m : MachineData} (H : HeadThere K c σ lines sh.data) (hI : HeadInv K c σ lines sh.data)
    (ho : AtOpenK K k c pR kr op n sh.data v o) (hv : ViewOf c back o.data m) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    {slot priv : BitVec 64 → Prop} (hsp : ∀ q, slot q ∨ priv q → K.Stk c q ∧ c.base.toNat + 16 ≤ q.toNat)
    (stop : MachineState → Prop) (stk : Nat → BitVec 64) (mem : DataMem) :
    let D := dispFor c.rt Sd c.X.T c.X.tbs c.X.off (K.job c n) c.X.cell σ lines 0 m slot priv stop stk mem
    EntryAt D ∧ D.SlotsOk ∧ D.wp = c.X.wp ∧ ∀ p, InRange (rspOf m) 8 p → OffRt σ c.X.T c.X.tbs c.X.off lines p := by
  intro D
  have hT := ho.T2
  have hf := hI.fr
  have PP := hI.pool hT
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have nw := (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hr : ∀ q, InRange (c.base + 8#64) 8 q → ¬ InRange c.X.p poolBytes q := fun q h h' ↦ by
    refine hI.stackX q (hf.frame_stk ?_) (.inl (.inl ⟨hT, hT, .inl h'⟩))
    unfold InRange at h ⊢
    bv_omega
  have hP : ∀ {a v : Nat}, a + 8 ≤ poolBytes → 392 ≤ a → a + 8 ≤ 512 ∨ 540 ≤ a →
      WordAt sh.data.dmem (c.X.p + BitVec.ofNat 64 a) 8 v → WordAt m.dmem (c.X.p + BitVec.ofNat 64 a) 8 v :=
    fun h1 h2 h3 hw ↦ hw.of_agree fun i hi ↦ by
      rw [add_add_ofNat]
      exact (hv.pool hr nw (by omega) (by omega) (by omega)).trans (ho.mem.pool _ (by omega) (by unfold OpenOff; omega))
  have hw := hP (by decide) (by decide) (by decide) (ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool).1
  have hwl := hP (by decide) (by decide) (by decide) (ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool).2
  have ewp : D.wp = c.X.wp := by
    show BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = _
    rw [hv.rdi, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have epm : ∀ q, PoolMem c.X.p c.X.wp c.X.T m.dmem q ↔ PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q :=
    poolMem_congr_of fun _ q hq ↦ hv.arr hI ho hq
  have marr : ∀ {i a : Nat}, i < c.X.T → a < workerBytes →
      InRange c.X.wp (workerBytes * c.X.T) (c.X.wp + BitVec.ofNat 64 (workerBytes * i + a)) := fun {i a} hi ha ↦ by
    have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    have h2 := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
    unfold NoWrap at h2
    rw [Nat.mul_succ] at h1
    refine ProverX64V3Clmul.Runtime.inRange_add ?_ (by omega)
    unfold workerBytes at *
    omega
  have eon : ∀ {i}, i < c.X.T → (WordAt m.dmem (onceAddr c.X.wp i) 4 0 ↔ WordAt sh.data.dmem (onceAddr c.X.wp i) 4 0) := fun hi ↦ by
    have e : ∀ j < 4, m.dmem.get? (onceAddr c.X.wp _ + BitVec.ofNat 64 j) = sh.data.dmem.get? (onceAddr c.X.wp _ + BitVec.ofNat 64 j) :=
      fun j hj ↦ by
        unfold onceAddr
        rw [add_add_ofNat, Nat.add_assoc]
        exact hv.arr hI ho (marr hi (by unfold workerOnce workerBytes; omega))
    exact ⟨fun h ↦ h.of_agree fun j hj ↦ (e j hj).symm, fun h ↦ h.of_agree e⟩
  have eth : ∀ {i}, i < c.X.T → threadOf m.dmem c.X.wp i = threadOf sh.data.dmem c.X.wp i := fun hi ↦ by
    unfold threadOf
    refine congrArg _ (wordOf_congr fun j hj ↦ ?_)
    rw [add_add_ofNat]
    exact hv.arr hI ho (marr hi (by unfold workerBytes; omega))
  have sret : ∀ q, scratchRet m (Sd + drainFrame) q → K.Stk c q ∧ q.toNat < c.base.toNat + 16 := fun q hq ↦ by
    unfold scratchRet at hq
    rw [hv.rsp] at hq
    have e : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat = c.base.toNat + 8 - (Sd + drainFrame) := by
      rw [BitVec.toNat_sub, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := Sd + drainFrame) (by omega)]
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq
    rw [hf.stk_iff]
    omega
  have scr : ∀ q, scratch m (Sd + drainFrame) q → scratchRet m (Sd + drainFrame) q := fun q hq ↦ by
    unfold scratch InRange at hq
    unfold scratchRet InRange
    omega
  have ret : ∀ q, InRange (rspOf m) 8 q → K.Stk c q ∧ q.toNat < c.base.toNat + 16 := fun q hq ↦ by
    rw [hv.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by omega), hbase] at hq
    rw [hf.stk_iff]
    omega
  -- no byte that the runtime could hand out
  have nrt : ∀ {q}, OffRt σ c.X.T c.X.tbs c.X.off lines q → (sh.data.dmem.get? q).isSome → ¬ RtMem σ c.X.T lines m.dmem q := by
    rintro q ⟨h1, -, h3⟩ h4 (h | h | ⟨i, hi, h⟩)
    · exact h1 h
    · exact not_isNone_of_isSome (hv.mapped ho h4) h
    · exact h3 i hi (.inr h)
  have ncl : ∀ {q}, OffRt σ c.X.T c.X.tbs c.X.off lines q → ∀ w < c.X.T, ¬ InRange (scratchCell (c.X.tbs w) c.X.off) scratchCellBytes q :=
    fun h w hw h' ↦ h.2.2 w hw (.inl h')
  -- a worker's number
  have hid : ∀ w < c.X.T, ∀ q, InRange (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 q →
      OffRt σ c.X.T c.X.tbs c.X.off lines q ∧ ¬ K.Stk c q ∧ (sh.data.dmem.get? q).isSome := fun w hw q hq ↦ by
    rcases id_cases H hw hq with ⟨-, h⟩ | ⟨-, h⟩
    · exact stat_off H hI (by omega) (.inr h)
    · exact thr_off H hI hT (.inl h)
  have idpm : ∀ w < c.X.T, ∀ q, InRange (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 q → ¬ PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q :=
    fun w hw q hq hp ↦ by
      obtain ⟨b, hb, hin⟩ := poolMem_live H hp
      exact (hI.tls w hw).2.2.2.2.2.2 q (.inr (.inl hq)) b hb hin
  have ids : WorkerIdsOk Sd c.X.T c.X.tbs c.X.off c.X.cell σ lines m := fun w hw q hq ↦ by
    obtain ⟨h1, h2, h3⟩ := hid w hw q hq
    refine ⟨h1, hv.mapped ho h3, fun h ↦ h2 (sret q h).1, fun h ↦ idpm w hw q hq ⟨hT, .inl ?_⟩, fun h ↦ ?_⟩
    · rw [hv.rdi] at h; exact counter_pool h
    · rcases id_cases H hw hq with ⟨rfl, -⟩ | ⟨-, h'⟩
      · exact H.cell0.symm
      · exact absurd (.inr (.inr h)) (H.late hT q h').2.2.1
  have hidD : ∀ q, D.Id q → ∃ w < c.X.T, InRange (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 q := fun q h ↦
    h.elim (fun h ↦ ⟨0, by omega, H.cell0 ▸ h⟩) fun h ↦ h.2
  have stw : ∀ q, StartMem σ c.X.T c.X.tbs q → ∀ w < c.X.T, ¬ InRange (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 q :=
    fun q h w hw ↦ (H.start hT).2.1.1 q h w hw
  have got : ∀ {q}, ¬ GotApart q 1 → (sh.data.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ K.Stk c q ∧
      ¬ PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q ∧ q ≠ c.X.it ∧ (∀ w < c.X.T, ¬ InScratch (scratchCell (c.X.tbs w) c.X.off) (lines w) q) ∧
      ∀ w < c.X.T, ¬ InRange (c.X.tbs w + addrOf workerIdDtpoffLabel) 8 q := fun {q} hq ↦ by
    have hsh : ¬ PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q := fun h ↦ hq (poolMem_off H hI h).1.2.1
    obtain ⟨l, hl, i, hi, hin⟩ : ∃ l ∈ runtimeSyms, ∃ i < 8, InRange q 1 (gotAddr l + BitVec.ofNat 64 i) := by
      unfold GotApart at hq
      simpa only [not_forall, not_not, exists_prop] using hq
    have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
    subst e
    refine ⟨got_mapped hI.rt hl hi, (hI.rt.2.2.1 l hl).2.2 i hi, hI.stkGot l hl i hi, hsh, fun e ↦ hq (e ▸ hI.pub.itGot),
      fun w hw h ↦ ?_, fun w hw h ↦ hq ((H.cellsGot w hw).2 _ (.inl h))⟩
    rcases h with h | h
    · exact (H.cellsGot w hw).1 l hl i hi h
    · exact hq (live_off hI ((hI.tls w hw).2.1 (line_pos h)) h).2.1
  -- the threads' records
  have started : ∀ {i}, 0 < i → i < c.X.T → WordAt sh.data.dmem (onceAddr c.X.wp i) 4 0 → threadOf sh.data.dmem c.X.wp i = σ.thr i :=
    fun h0 hi h ↦ (H.live.2.2.2 _ h0 hi).2.2 h
  -- the pool's bytes
  have barC : ∀ q, D.PoolBar q → PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q ∨ StartMem σ c.X.T c.X.tbs q ∨ ¬ GotApart q 1 := by
    intro q hq
    unfold Disp.PoolBar at hq
    rw [ewp] at hq
    rcases hq with h | h | ⟨i, hi, h0, hw, h⟩ | h | ⟨-, h⟩
    · exact .inl ⟨hT, .inl (hv.rdi ▸ h)⟩
    · exact .inl ((epm q).1 (hv.rdi ▸ h))
    · refine .inr (.inl (.inl ⟨i, h0, hi, .inl ?_⟩))
      rw [← started h0 hi ((eon hi).1 hw), ← eth hi]
      exact h
    · refine .inr (.inr fun hg ↦ ?_)
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
      exact hg "__tls_get_addr" (by decide) j hj (DispKit.inRange_self _)
    · exact .inr (.inl h)
  have barOff : ∀ q, D.PoolBar q → ¬ K.Stk c q ∧ ¬ D.Id q ∧ ¬ RtMem σ c.X.T lines m.dmem q ∧
      ∀ w < c.X.T, ¬ InRange (scratchCell (c.X.tbs w) c.X.off) scratchCellBytes q := fun q hq ↦ by
    rcases barC q hq with h | h | h
    · obtain ⟨h1, h2, h3⟩ := poolMem_off H hI h
      exact ⟨h2, fun hi ↦ (hidD q hi).elim fun w hw ↦ idpm w hw.1 q hw.2 h, nrt h1 h3, ncl h1⟩
    · obtain ⟨h1, h2, h3⟩ := thr_off H hI hT (.inl (.inl h))
      exact ⟨h2, fun hi ↦ (hidD q hi).elim fun w hw ↦ stw q h w hw.1 hw.2, nrt h1 h3, ncl h1⟩
    · obtain ⟨g1, g2, g3, -, -, g4, g5⟩ := got h
      refine ⟨g3, fun hi ↦ (hidD q hi).elim fun w hw ↦ g5 w hw.1 hw.2, ?_, fun w hw h' ↦ g4 w hw (.inl h')⟩
      rintro (h' | h' | ⟨i, hi, h'⟩)
      · exact g2 h'
      · exact not_isNone_of_isSome (hv.mapped ho g1) h'
      · exact g4 i hi (.inr h')
  have vtO : ∀ q, InRange (addrOf K.vt + BitVec.ofNat 64 vtableCall) 8 q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q ∧
      (m.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact ⟨(hI.vt.2 i hi).1, (hI.vt.2 i hi).2, hv.mapped ho (hI.vt.1.1.1 i hi)⟩
  have mold : ∀ q, ¬ K.Stk c q → ¬ PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q → q ≠ c.X.it →
      m.dmem.get? q = sh.data.dmem.get? q := fun q h1 h2 h3 ↦ hv.old hI ho h1 h2 h3
  have rold : ∀ q, ThreadRo q → m.dmem.get? q = sh.data.dmem.get? q := fun q hq ↦
    mold q (H.thr q (.inr hq)).2.1 (H.ro q hq).1 (H.thr q (.inr hq)).2.2
  have rtE : RtAt c.rt σ m.dmem := rtAt_congr hI.rt
    (fun q hq ↦ mold q (fun h ↦ hI.stkOwn q h hq) (fun h ↦ PP.own q h hq) fun e ↦ hI.pub.itOwn (e ▸ hq))
    (fun b hb q hq ↦ hv.mapped ho (live_mapped hI.rt hb hq)) fun l hl i hi ↦
      mold _ (hI.stkGot l hl i hi) (PP.got l hl i hi) fun e ↦ hI.pub.itGot l hl i hi (e ▸ DispKit.inRange_self _)
  have tlsE : TlsScratch σ c.X.T c.X.tbs c.X.off lines m.dmem := fun w hw ↦ by
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hI.tls w hw
    refine ⟨LocalJob.scratchAt_congr k1 (fun q hq ↦ mold q (H.cells w hw q hq).2.1 (fun hp ↦ ?_) (H.cells w hw q hq).2.2) fun i hi ↦
      hv.mapped ho (k1.2.2.2.2.2.2.2.1 i hi), k2, k3, k4, k5, fun p hp ↦ ⟨hv.mapped ho (k6 p hp).1, (k6 p hp).2⟩, k7⟩
    obtain ⟨b, hb, hin⟩ := poolMem_live H hp
    exact k7 q (.inl hq) b hb hin
  have statD : ∀ q, DispatchStatics c.X.cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → Statics q ∨ InRange c.X.cell 8 q :=
    fun q hq ↦ by
      rcases hq with (h | h | h) | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inr h
      · exact .inl (.inr (.inr h))
  have there : PoolThere Sd c.X.T c.X.tbs c.X.off c.X.cell σ lines (K.job c n) c.X.wp m := by
    refine ⟨hT, hv.rdi ▸ PP.align, ?_, ?_, fun _ ↦ ⟨fun q hq ↦ hv.mapped ho ((H.start hT).1 q hq), (H.start hT).2.1, ?_⟩,
      H.tls0, ids, fun q hq ↦ ?_, fun q hq ↦ ?_, hv.rdi ▸ H.late,
      fun q hq ↦ ⟨fun h ↦ (H.ro q hq).1 ((epm q).1 (hv.rdi ▸ h)), (H.ro q hq).2⟩, fun q hq ↦ ?_⟩
    · rw [hv.rdi]; exact ⟨hw, hwl⟩
    · rw [hv.rdi]
      refine ⟨H.live.1, H.live.2.1, fun i hi h ↦ ?_, fun i h0 hi ↦ ⟨(H.live.2.2.2 i h0 hi).1, (H.live.2.2.2 i h0 hi).2.1, fun h ↦ ?_⟩⟩
      · rw [eth hi]; exact H.live.2.2.1 i hi ((eon hi).1 h)
      · rw [eth hi]; exact started h0 hi ((eon hi).1 h)
    · obtain ⟨t1, t2, t3, t4⟩ := (H.start hT).2.2
      refine ⟨fun l hl ↦ (t1 l hl).of_agree fun i hi ↦ rold _ (.inl (.inl ⟨l, hl, ?_⟩)),
        t2.of_agree fun i hi ↦ rold _ (.inl (.inr (.inl ?_))), t3.of_agree fun i hi ↦ rold _ (.inl (.inr (.inr ?_))),
        fun l hl ↦ (t4 l hl).of_agree fun i hi ↦ rold _ (.inr ⟨l, hl, ?_⟩)⟩ <;>
      · unfold InRange
        bv_omega
    · have key : OffRt σ c.X.T c.X.tbs c.X.off lines q ∧ ¬ K.Stk c q := by
        rcases hq with h | h | h | h | h
        · have := poolMem_off H hI ((epm q).1 (hv.rdi ▸ h)); exact ⟨this.1, this.2.1⟩
        · have := stat_off H hI (by omega) (statD q (.inl h)); exact ⟨this.1, this.2.1⟩
        · have := stat_off H hI (by omega) (statD q (.inr h)); exact ⟨this.1, this.2.1⟩
        · have := H.thr q (.inl h); exact ⟨this.1, this.2.1⟩
        · have := H.thr q (.inr h); exact ⟨this.1, this.2.1⟩
      exact ⟨key.1, fun h ↦ key.2 (sret q h).1⟩
    · exact PP.statics q ((epm q).1 (hv.rdi ▸ hq))
    · obtain ⟨h1, h2, h3⟩ := H.vt q hq
      exact ⟨h1, h2, fun h ↦ (vtO q hq).1 (sret q h).1, fun h ↦ (vtO q hq).2.1 (.inl (.inl ⟨hT, (epm q).1 (hv.rdi ▸ h)⟩)), h3⟩
  have spO : ∀ q, slot q ∨ priv q → OffRt σ c.X.T c.X.tbs c.X.off lines q ∧ (sh.data.dmem.get? q).isSome ∧
      ¬ scratchRet m (Sd + drainFrame) q ∧ ¬ D.Id q := fun q hq ↦ by
    obtain ⟨h1, h2⟩ := hsp q hq
    refine ⟨(stk_off H hI h1).1, (stk_off H hI h1).2, fun h ↦ ?_, fun h ↦ (hidD q h).elim fun w hw ↦ (hid w hw.1 q hw.2).2.1 h1⟩
    have := (sret q h).2
    omega
  refine ⟨⟨ids, fun _ ↦ rfl, rtE, tlsE, fun q hq ↦ ?_, fun q hq h ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, by rw [ewp]; exact there⟩,
    fun q hq ↦ ?_, ewp, fun p hp ↦ (stk_off H hI (ret p hp).1).1⟩
  · rcases hq with h | h | h
    · have := stk_off H hI (sret q (scr q h)).1
      exact ⟨this.1, hv.mapped ho this.2⟩
    · obtain ⟨w, hw, h⟩ := hidD q h
      exact ⟨(hid w hw q h).1, hv.mapped ho (hid w hw q h).2.2⟩
    · have := poolMem_off H hI ⟨hT, .inl (counter_pool (hv.rdi ▸ h))⟩
      exact ⟨this.1, hv.mapped ho this.2.2⟩
  · obtain ⟨w, hw, h'⟩ := hidD q hq
    exact (hid w hw q h').2.1 (sret q (scr q h)).1
  · rcases hq with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := barOff q h
      exact ⟨fun h ↦ h1 (sret q (scr q h)).1, h2, h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := spO q (.inr h)
      exact ⟨fun h ↦ h3 (scr q h), h4, nrt h1 h2, ncl h1⟩
  · have fin : OffRt σ c.X.T c.X.tbs c.X.off lines q → ¬ K.Stk c q → (sh.data.dmem.get? q).isSome →
        ¬ scratch m (Sd + drainFrame) q ∧ ¬ RtMem σ c.X.T lines m.dmem q ∧
          ∀ w < c.X.T, ¬ InRange (scratchCell (c.X.tbs w) c.X.off) scratchCellBytes q :=
      fun h1 h2 h3 ↦ ⟨fun h ↦ h2 (sret q (scr q h)).1, nrt h1 h3, ncl h1⟩
    rcases hq with h | h | h | ⟨w, hw, h⟩ | h | h | ⟨-, h⟩ | h
    · have := stat_off H hI (by omega) (statD q (.inl h)); exact fin this.1 this.2.1 this.2.2
    · obtain ⟨h1, h2, -⟩ := H.vt q h
      refine ⟨fun h' ↦ (vtO q h).1 (sret q (scr q h')).1, ?_, fun w hw h' ↦ h2 w hw (.inl h')⟩
      rintro (h' | h' | ⟨i, hi, h'⟩)
      · exact h1 h'
      · exact not_isNone_of_isSome (vtO q h).2.2 h'
      · exact h2 i hi (.inr h')
    · have := stat_off H hI (by omega) (statD q (.inr h)); exact fin this.1 this.2.1 this.2.2
    · have := hid w hw q h; exact fin this.1 this.2.1 this.2.2
    · obtain ⟨h1, h2⟩ := stk_off H hI (ret q h).1
      refine ⟨fun h' ↦ ?_, nrt h1 h2, ncl h1⟩
      unfold scratch InRange at h'
      unfold InRange at h
      have h : (q - rspOf m).toNat < 8 := h
      have h' : (q - (rspOf m - BitVec.ofNat 64 (Sd + drainFrame))).toNat < Sd + drainFrame := h'
      have := (rspOf m).isLt
      bv_omega
    · obtain ⟨g1, g2, g3, -, -, g4, -⟩ := got h
      refine ⟨fun h' ↦ g3 (sret q (scr q h')).1, ?_, fun w hw h' ↦ g4 w hw (.inl h')⟩
      rintro (h' | h' | ⟨i, hi, h'⟩)
      · exact g2 h'
      · exact not_isNone_of_isSome (hv.mapped ho g1) h'
      · exact g4 i hi (.inr h')
    · have := thr_off H hI hT (.inr h); exact fin this.1 this.2.1 this.2.2
    · obtain ⟨h1, h2, h3, -⟩ := spO q (.inl h)
      exact ⟨fun h ↦ h3 (scr q h), nrt h1 h2, ncl h1⟩
  · obtain ⟨h1, h2, h3, h4⟩ := spO q hq
    have hs := (hsp q hq).1
    have nst : ¬ Statics q ∧ ¬ InRange c.X.cell 8 q := ⟨fun h ↦ hI.stackX q hs (.inr (.inl h)), fun h ↦ hI.stackX q hs (.inr (.inr (.inr h)))⟩
    refine ⟨hv.mapped ho h2, h3, h4, fun h ↦ (barOff q h).1 hs, h1, fun h ↦ (statD q (.inl h)).elim nst.1 nst.2,
      fun h ↦ (vtO q h).1 hs, fun h ↦ (statD q (.inr h)).elim nst.1 nst.2, fun h ↦ (H.thr q (.inr h)).2.1 hs⟩

end

end

#guard_axioms exists_view
#guard_axioms viewPre
#guard_axioms viewEntry

end ProverX64V3Clmul.DispKit
