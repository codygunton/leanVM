module

public import ProverX64V3Clmul.Pool.FinishCall.AppendIdle
public import ProverX64V3Clmul.Trace.Append.Body.Ret

/-!
# What is left after `RowSet::append`'s call in `finish`, kept across each later free (x86-64)

`LeftOff`: from `RowSet::append`'s return on, memory against the call's entry `m`. Each byte that the call does not touch (`Idle`,
so `run`'s frame) is as at the call; each block that the call does not own (`Outside`) is live, its bytes off the pool the same, but the blocks `D`
freed since; the six tables hold what the append left (`TabFin`); the runtime is in place and the pool is between two dispatches,
in the terms of `finish`'s own start `L567` (`PoolLeftNew`), which is what the next dispatch asks (`EntryOk.later`).

`Here.left` gives it at the return (`AppendRetOff`), `LeftOff.free` keeps it across a `free` of a `Foreign` block,
`LeftOff.frees` across a drop of several, and `LeftOff.write` across a write in the frame. The blocks that
`finish` frees are such blocks: the parts' array (`Here.pp_foreign`) and the count pass's buffer (`Here.buf_foreign`). So is
`steps`' block (`Here.steps_foreign`), which `finish` has grown and which stays.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl InLive not_own_of_live isSome_not_isNone)
open ProverX64V3Clmul.Trace.Append.Body (Idle Outside OffPool Foreign TabFin TabFinSep XFree XFrees outBlk AppendRetOff LockFree PoolWayFreeNew lines_eq
  tls_frees
  CallSince.trans')

@[expose] public section

/-- The stack of a call of `S` bytes from the frame at `R`, its return slot included. -/
abbrev callStk (R : BitVec 64) (S : Nat) : BitVec 64 → Prop := InRange (R - BitVec.ofNat 64 (S + 8)) (S + 8)

namespace FinG

section
variable [Kraken.Labels]

/-- **The pool between two dispatches** (two threads or more), the runtime at `σ`, the lines `l`, memory `d`, from `L567`: what
`EntryOk.later` and `poolReady_of_since` ask of a later call. -/
structure PoolLeft (F : FinG) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  since : CallSince F.T F.p F.wp F.rs0 F.σ F.lines F.d σ l d
  live : ∀ b ∈ F.σ.live, (∀ i < F.T, b ≠ lineBlock (F.lines i)) → b ∉ F.rs0 → b ∈ σ.live
  idle : PoolIdle F.p F.wp F.T d
  ro : ∀ q, ThreadRo q → d.get? q = F.d.get? q
  tls : TlsScratch σ F.T F.tbs F.off l d

/-- **After `RowSet::append`'s call `m`**, the blocks `D` freed since and the frame's bytes `W` written: the runtime at `σ`, the
lines `l`, memory `d`. -/
structure Left (F : FinG) (rt : Runtime) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (σ' : RtState) (pp : BitVec 64)
    (m : MachineData) (D : List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) (σ : RtState) (l : Nat → BitVec 64 × Nat)
    (d : DataMem) : Prop where
  rt : RtAt rt σ d
  threads : SameThreads σ' σ
  stk : ∀ q, callStk F.R F.Sap q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  idle : ∀ q, Idle F.Sap (F.callG m2 l2 σ' pp) m q → (¬ W q → d.get? q = m.dmem.get? q) ∧ (d.get? q).isSome ∧ ¬ σ.own q ∧
    ¬ InLive σ q
  foreign : ∀ b, Foreign (F.callG m2 l2 σ' pp) m b → b ∉ D → b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q
  it : WordAt d F.it 1 0 ∧ ¬ σ.own F.it ∧ ¬ InLive σ F.it
  fin : ∃ (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64), (∀ t, TabFin t 6 (F.callG m2 l2 σ' pp) m σ d (hc t) (cp t)) ∧
    ∀ t t' : Tbl, t ≠ t' → ∀ b ∈ outBlk t (F.callG m2 l2 σ' pp) (hc t) (cp t),
      b ∉ outBlk t' (F.callG m2 l2 σ' pp) (hc t') (cp t')
  lines : 2 ≤ F.T → ∀ b, Foreign (F.callG m2 l2 σ' pp) m b → ∀ i < F.T, 0 < (l i).2 → lineBlock (l i) ≠ b
  pool : 2 ≤ F.T → F.PoolLeft σ l d

/-- **`PoolLeft`, and what the new live blocks are made of**: each byte of a block that is not live at `L567` is loose there. -/
structure PoolLeftNew (F : FinG) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) : Prop extends PoolLeft F σ l d where
  new : ∀ b ∈ σ.live, b ∉ F.σ.live → ∀ q, InRange b.1 b.2 q → Loose F.σ F.T F.lines F.rs0 F.d q

/-- **`Left`, the strong form**: after `RowSet::append`'s call `m`, the blocks `D` freed since and the frame's bytes `W` written: the runtime at `σ`, the
lines `l`, memory `d`. -/
structure LeftOff (F : FinG) (rt : Runtime) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (σ' : RtState) (pp : BitVec 64)
    (m : MachineData) (D : List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) (σ : RtState) (l : Nat → BitVec 64 × Nat)
    (d : DataMem) : Prop where
  rt : RtAt rt σ d
  threads : SameThreads σ' σ
  stk : ∀ q, callStk F.R F.Sap q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  scr : ∀ q, scratchRet m (F.Sap + 224) q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  idle : ∀ q, Idle F.Sap (F.callG m2 l2 σ' pp) m q → (¬ W q → d.get? q = m.dmem.get? q) ∧ (d.get? q).isSome ∧ ¬ σ.own q ∧
    ¬ InLive σ q
  outside : ∀ b, Outside (F.callG m2 l2 σ' pp) b → b ∉ D →
    b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q → OffPool (F.callG m2 l2 σ' pp) m q → d.get? q = m.dmem.get? q
  it : WordAt d F.it 1 0 ∧ ¬ σ.own F.it ∧ ¬ InLive σ F.it
  fin : ∃ (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64), (∀ t, TabFinSep t 6 (F.callG m2 l2 σ' pp) m σ d (hc t) (cp t)) ∧
    ∀ t t' : Tbl, t ≠ t' → ∀ b ∈ outBlk t (F.callG m2 l2 σ' pp) (hc t) (cp t),
      b ∉ outBlk t' (F.callG m2 l2 σ' pp) (hc t') (cp t')
  lines : 2 ≤ F.T → ∀ b, Outside (F.callG m2 l2 σ' pp) b → ∀ i < F.T, 0 < (l i).2 → lineBlock (l i) ≠ b
  pool : 2 ≤ F.T → F.PoolLeftNew σ l d

end

end FinG

end

public section

/-- The lock's five bytes from the futex word's four and the poison byte. -/
theorem five_of_lockFree {C : Trace.Append.CallG} {d : DataMem} (h : LockFree C d) :
    WordAt d (C.p + BitVec.ofNat 64 poolDispatchLock) 5 0 := by
  have z : ∀ i < 5, WordAt d (C.p + BitVec.ofNat 64 poolDispatchLock + BitVec.ofNat 64 i) 1 0 := fun i hi ↦ by
    by_cases h4 : i < 4
    · exact WordAt.zero_sub h.word (by omega)
    · obtain rfl : i = 4 := by omega
      rw [add_ofNat_add_ofNat]
      exact h.poison
  refine wordAt_of_digits (Nat.pow_pos (by decide)) fun i hi ↦ ?_
  have hs := (z i hi).1 0 (by decide)
  have hz := wordOf_zero_byte (z i hi).2 (i := 0) (by decide)
  rw [BitVec.add_zero] at hs hz
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  rw [hb] at hz ⊢
  simp only [Option.getD_some] at hz
  simp [hz]

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ1 σ2 σ' σ σE : RtState} {l1 l2 l : Nat → BitVec 64 × Nat}
  {m1 m2 d1 dS d dE : DataMem} {hh : VecHdr} {pp b : BitVec 64} {m : MachineData} {D : List (BitVec 64 × Nat)}
  {W W1 : BitVec 64 → Prop}

/-! ## The stack of a call from the frame -/

theorem FinPre.callStk_stk (h : F.FinPre rt) {q : BitVec 64} (hq : callStk F.R F.Sap q) : stk F.R F.S q := by
  have hlo := h.stack.frame.lo
  have hs := h.stack.sap
  have e1 : (F.R - BitVec.ofNat 64 (F.Sap + 8)).toNat = F.R.toNat - (F.Sap + 8) := KeccakGkr.toNat_sub_of_le (by omega)
  have e2 := h.stack.frame.stkBase
  have := q.isLt
  have := F.R.isLt
  unfold callStk InRange at hq
  unfold stk InRange
  rw [BitVec.toNat_sub, e1] at hq
  rw [BitVec.toNat_sub, e2]
  omega

section
variable (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m)
include H

/-- That stack is part of the one `RowSet::append` had. -/
theorem Here.callStk_scr {q : BitVec 64} (hq : callStk F.R F.Sap q) : scratchRet m (F.Sap + 224) q := by
  have hlo := H.pre.stack.frame.lo
  have hs := H.pre.stack.sap
  have e0 := H.pre.stack.frame.fb
  have e1 : (F.R - BitVec.ofNat 64 (F.Sap + 8)).toNat = F.R.toNat - (F.Sap + 8) := KeccakGkr.toNat_sub_of_le (by omega)
  have e2 : (F.R - 8#64 - BitVec.ofNat 64 (F.Sap + 224)).toNat = F.R.toNat - 8 - (F.Sap + 224) := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [e0]; omega), e0]
  have := q.isLt
  have := F.R.isLt
  unfold callStk InRange at hq
  unfold scratchRet InRange
  rw [show rspOf m = F.R - 8#64 from H.cm.rsp, BitVec.toNat_sub, e2]
  rw [BitVec.toNat_sub, e1] at hq
  omega

/-- A word of the frame that `finish` set before the call is there at the call. -/
theorem Here.frameW {o v : Nat} (ho : o + 8 ≤ 2448) (hw : WordAt m2 (F.R + BitVec.ofNat 64 o) 8 v) :
    WordAt m.dmem (F.R + BitVec.ofNat 64 o) 8 v := by
  have hF := H.pre.stack.frame
  refine (H.after.restPre.word H.k1 H.s1 H.cm.sm ho hw).of_agree fun i hi ↦ H.cm.same _ fun hr ↦ ?_
  have e := hF.off_toNat (o := o + i) (by omega)
  have f := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  rw [add_ofNat_add_ofNat] at hr
  change InRange (F.R - 8#64) 8 _ at hr
  unfold InRange at hr
  rw [BitVec.toNat_sub, f, e] at hr
  omega

/-! ## The blocks that `finish` made -/

/-- A byte of `L567`'s runtime's memory that the pool's code uses is `Old`: so none of a block made since. -/
theorem Here.pool_old {q : BitVec 64}
    (hq : PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q ∧ (F.d.get? q).isSome) : F.Old q := by
  obtain ⟨h1, h2, -, h4⟩ := (H.pre.pool.entry .xor).shared.2.2.2.1 q hq.1
  exact (H.pre.clean hq.2 h1 h2 (fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hin⟩)
    fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hin⟩).1

/-- **A live block made of bytes that `L567` did not have as its own is `Foreign`** for the call, unless it is a line. -/
theorem Here.foreign_of {b : BitVec 64 × Nat} (hl : b ∈ σ'.live) (hb : ∀ q, InRange b.1 b.2 q → ¬ F.Old q)
    (hn : ∀ i < F.T, lineBlock (l2 i) ≠ b) : Foreign (F.callG m2 l2 σ' pp) m b where
  live := hl
  notSf := fun hs ↦ by
    have hs' : b ∈ F.A.sfBlks ++ F.A.Bs := List.mem_append_left _ hs
    have hq := inRange_first (H.pre.app_pos hs').1
    exact hb _ hq (H.pre.app_blk hs' hq)
  pool := fun hT q hq ↦ by
    have Fct := since_facts hT (H.pre.pool.entry .xor) (H.since hT) fun b hb hn hr ↦ H.blk_live hb hn fun hs ↦
      hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hs))))
    exact ⟨fun hp ↦ hb q hq (H.pool_old (Fct.poolB q hp)),
      fun hp ↦ hb q hq (H.pool_old (Fct.late q (lateMem_same H.threads hp)))⟩
  line := fun _ i hi _ ↦ hn i hi

/-- The parts' array. -/
theorem Here.pp_foreign (hL : F.L ≠ 0) : Foreign (F.callG m2 l2 σ' pp) m (pp, 24 * F.L) :=
  H.foreign_of (H.cm.parts hL).live (fun _ hq ho ↦ H.not_born ho (H.pp_born hL hq)) fun _ hi ↦ H.pp_line hL hi

/-- **`steps`' block**, as `finish` has grown it. -/
theorem Here.steps_foreign {b : BitVec 64 × Nat} (hb : b ∈ hh.block 200) : Foreign (F.callG m2 l2 σ' pp) m b := by
  have hl := (H.cm.sm.blk b hb).1
  have hq : ∀ q, InRange b.1 b.2 q → ((F.C σ2 m2).at d1).Born q := fun q hq ↦ H.cm.sm.born q ⟨b, hb, hq⟩
  exact H.foreign_of hl (fun q h1 ho ↦ H.not_born ho (hq q h1)) fun _ hi ↦
    H.born_line (H.cm.sm.rt.2.1.2.2 b hl).2.2.2.2.1 hq hi

/-- **The count pass's buffer.** -/
theorem Here.buf_foreign (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) (hL : F.L ≠ 0) :
    Foreign (F.callG m2 l2 σ' pp) m (b, 8 * F.L) := by
  obtain ⟨h1, h2, h3⟩ := hC.bufLive hL
  have hr : ∀ q, InRange b (8 * F.L) q → RtMem F.σ F.T F.lines F.d q := fun q hq ↦ by
    have := h2 _ hq
    rw [addr_of_sub'] at this
    exact hF.reach.rtMem this
  refine H.foreign_of (H.cm.sm.live _ h1 fun hs ↦ ?_) (fun q hq ho ↦ ho.1 (hr q hq)) fun i hi e ↦ h3 i hi e.symm
  have hq : InRange b (8 * F.L) b := inRange_first (b := (b, 8 * F.L)) (by show 0 < 8 * F.L; omega)
  exact H.pre.steps_notRt ⟨_, hs, hq⟩ (hr _ hq)

/-! ## At the return -/

/-- **The pool at `RowSet::append`'s return**, from `L567`. -/
theorem Here.poolLeft (hT : 2 ≤ F.T) (wf : PoolWayFreeNew rt (F.callG m2 l2 σ' pp) m σ l d) : F.PoolLeftNew σ l d := by
  have w := wf.way
  refine
    { since := CallSince.trans' (H.since hT) w.since fun q hq ↦ H.regs_loose hq
      live := fun b0 h0 hn hr ↦ ?_
      new := fun b0 hb0 hn q hq ↦ by
        by_cases h1 : b0 ∈ σ'.live
        · by_cases h2 : b0 ∈ σ2.live
          · exact .inl (H.after.reach.newLive b0 h2 hn q hq)
          · have h3 := (H.cm.sm.liveIn b0 h1).resolve_left h2 _ hq
            rw [addr_of_sub'] at h3
            by_cases h4 : RtMem F.σ F.T F.lines F.d q
            · exact .inl h4
            · obtain ⟨s, hs, hin⟩ := Classical.not_not.1 fun h5 ↦ H.not_born ⟨h4, h5⟩ h3
              exact .inr ⟨s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hs))), hin⟩
        · exact (w.new b0 hb0 h1 q hq).elim (fun h3 ↦ (H.since hT).loose (.inl h3)) H.regs_loose
      idle :=
        { lock := five_of_lockFree (C := F.callG m2 l2 σ' pp) wf.free
          panicLock := by unfold poolPanicLock; exact wf.result.mutex
          payload := by unfold poolPanicPayload; exact wf.result.payload
          closed := wf.closed
          workers := w.workers
          len := w.len }
      ro := fun q hq ↦ (w.ro q hq).trans (H.ro hT hq)
      tls := w.tls }
  have hs : b0 ∉ F.h0.block 200 := fun hs ↦ hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_left _ hs))))
  have hq := inRange_first (H.pre.live.2.2 b0 h0).2.2.2.2.1
  have old := H.pre.blk_old h0 hn hs hq
  refine w.live b0 (H.blk_live h0 hn hs) (fun i hi e ↦ old.1 (H.line_rt hi ?_)) fun hm ↦ ?_
  · change b0 = lineBlock (l2 i) at e
    rw [← e]
    exact hq
  · rcases mem_regs hm with hm | ⟨hL, rfl⟩
    · exact hr hm
    · exact H.not_born old (H.pp_born hL hq)

omit H in
/-- A `Foreign` block is live with all its bytes. -/
theorem LeftOff.foreign (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) (b : BitVec 64 × Nat) (hb : Foreign (F.callG m2 l2 σ' pp) m b) (hD : b ∉ D) :
    b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q :=
  have k := w.outside b hb.toOutside hD
  ⟨k.1, fun q hq ↦ k.2 q hq (hb.off hq)⟩

omit H in
/-- **`Left` from `LeftOff`.** -/
theorem LeftOff.toLeft (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) : F.Left rt l2 m2 σ' pp m D W σ l d where
  rt := w.rt
  threads := w.threads
  stk := w.stk
  idle := w.idle
  foreign := w.foreign
  it := w.it
  fin := have ⟨hc, cp, f, g⟩ := w.fin; ⟨hc, cp, fun t ↦ (f t).toTabFin, g⟩
  lines := fun hT b hb ↦ w.lines hT b hb.toOutside
  pool := fun hT ↦ (w.pool hT).toPoolLeft

/-- **`LeftOff` at `RowSet::append`'s return.** -/
theorem Here.left {st : MachineState} (r : AppendRetOff rt F.Sap (F.callG m2 l2 σ' pp) m σ l st) :
    F.LeftOff rt l2 m2 σ' pp m [] (fun _ ↦ False) σ l st.data.dmem where
  rt := r.rtAt
  threads := r.threads
  stk := fun q hq ↦ r.stk q (H.callStk_scr hq)
  scr := r.stk
  idle := fun q hq ↦ have o := r.out.idle q hq
    ⟨fun _ ↦ o.1, by rw [o.1]; exact hq.mapped, o.2⟩
  outside := fun b hb _ ↦ ⟨(r.out.outside b hb).1, (r.out.outside b hb).2.1⟩
  it := r.it
  fin := by
    have h6 : ∀ t : Tbl, t.idx < 6 := fun t ↦ Nat.lt_succ_of_le t.idx_le
    obtain ⟨hc, cp, f, g⟩ := r.out.fin
    exact ⟨hc, cp, fun t ↦ f t (h6 t), fun t t' ↦ g t t' (h6 t) (h6 t')⟩
  lines := fun hT b hb ↦ (r.out.outside b hb).2.2 hT l (r.way hT).1.way.tls
  pool := fun hT ↦ H.poolLeft hT (r.way hT).1

end

/-! ## Across a free -/

/-- **The pool across a call that gives back live blocks**, none a line, each made of bytes that `L567` did not have as its own or
one of the blocks `rs0`. -/
theorem PoolLeftNew.frees (h : F.FinPre rt) (hT : 2 ≤ F.T) (w : F.PoolLeftNew σ l d) (la : LiveApart σ d) {bl : List (BitVec 64 × Nat)}
    (x : XFrees rt F.Sap F.R σ d σE dE bl) (hbl : ∀ b ∈ bl, b ∈ σ.live)
    (hbR : ∀ b ∈ bl, (∀ q, InRange b.1 b.2 q → ¬ F.Old q) ∨ b ∈ F.rs0)
    (hlb : ∀ i < F.T, 0 < (l i).2 → lineBlock (l i) ∉ bl) : F.PoolLeftNew σE l dE := by
  have E := h.pool.entry .xor
  have Fct := since_facts hT E w.since w.live
  have steps0 : ∀ {r}, r ∈ F.h0.block 200 → r ∈ F.rs0 := fun hs ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_left _ hs)))
  have hbL : ∀ q, InRegions bl q → Loose F.σ F.T F.lines F.rs0 F.d q := fun q ⟨b, hb, hq⟩ ↦ by
    rcases hbR b hb with hO | hr
    · by_cases hs : InRegions (F.h0.block 200) q
      · obtain ⟨r, hr, hin⟩ := hs
        exact .inr ⟨r, steps0 hr, hin⟩
      · exact .inl (Classical.byContradiction fun hn ↦ hO q hq ⟨hn, hs⟩)
    · exact .inr ⟨b, hr, hq⟩
  -- A byte that is not the call's.
  have keep : ∀ {q}, (F.d.get? q).isSome → ¬ scratchRet F.m0 F.S0 q → ¬ F.σ.own q →
      ¬ ProverAsm.Statement.Commit.X64.InRegions (F.sc.regions F.T) q →
      ¬ ProverAsm.Statement.Commit.X64.InRegions F.rs0 q → (d.get? q).isSome → ¬ σ.own q → dE.get? q = d.get? q :=
    fun {q} hm hs ho hl hr hm' ho' ↦ x.keepAt hm' ho' (fun hc ↦ hs (h.stack.low q (h.callStk_stk hc))) fun ⟨b, hb, hin⟩ ↦ by
      rcases hbR b hb with hO | hb
      · exact hO _ hin (h.clean hm hs ho hl hr).1
      · exact hr ⟨b, hb, hin⟩
  have pb : ∀ {q}, PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q → dE.get? q = d.get? q := fun {q} hq' ↦ by
    have hm := E.poolBytes_mapped hT hq'
    have a := Fct.shared q hq' hm
    obtain ⟨h1, h2, -, h4⟩ := E.shared.2.2.2.1 q hq'
    exact keep hm h1 h2 (fun ⟨r, hr, hi⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hi⟩)
      (fun ⟨r, hr, hi⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hi⟩) a.2.2 a.1.1
  have pm : ∀ {q}, PoolMem F.p F.wp F.T F.d q → dE.get? q = d.get? q := fun hq ↦ pb (.inl (.inl hq))
  -- A worker's `WORKER_ID` is of the pool's threads' bytes.
  have pid : ∀ q, IdMem F.T σ.tls q → dE.get? q = d.get? q := fun q ⟨i, _, hi, hx⟩ ↦ by
    rw [w.since.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
    exact pb (.inr (.inl ⟨i, hi, .inr hx⟩))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hanw, -, -⟩ := (E.ready.1.2.1 hT).pool
  exact
    { since := CallSince.trans' (rs' := bl) w.since
        (.of_agree (fun q hn hm ↦ x.kept q (fun h' ↦ hn (h'.elim (fun ho ↦ .inl (.inl ho))
            fun hin ↦ .inr hin)) hm)
          (fun q hq ↦ by
            rcases x.own q hq with h1 | h1 | h1
            · exact .inl (.inl h1)
            · exact .inl (.inr (.inl h1))
            · exact .inr h1)
          (fun w' hw _ h' ↦ .inl (.inr (.inr ⟨w', hw, h'⟩))) x.threads hanw
          (fun q hq ↦ pm ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide)
            (by decide))) fun hq ↦ .inr (.inl hq)⟩) pid)
        fun q hq ↦ hbL q hq
      live := fun b0 h0 hn hr ↦ by
        refine (x.live b0).mpr ⟨w.live b0 h0 hn hr, fun hb ↦ ?_⟩
        rcases hbR b0 hb with hO | hb
        · have hq := inRange_first (h.live.2.2 b0 h0).2.2.2.2.1
          exact hO _ hq (h.blk_old h0 hn (fun hs ↦ hr (steps0 hs)) hq)
        · exact hr hb
      new := fun b0 hb0 ↦ w.new b0 ((x.live b0).mp hb0).1
      idle := w.idle.of_agree fun i hi ↦ pm ⟨hT, .inl (inRange_ofLt hi)⟩
      ro := fun q hq ↦ by
        obtain ⟨h1, h2, -, h4, -⟩ := E.shared.2.2.2.2.1 hT q hq
        have a := Fct.ro q hq
        exact (keep ((E.shared.2.2.2.2.2 hT).1 q (.inr hq)) h1 h2 h4 (E.ro hT q hq) a.2.2 a.1.1).trans (w.ro q hq)
      tls := tls_frees w.tls la x hbl hlb fun i hi q hq hs ↦ h.cell_stk hi hq (h.callStk_stk hs) }

/-- **`LeftOff` across a call that gives back blocks `bl`** that the append does not own, none freed before. -/
theorem LeftOff.frees (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d)
    {bl : List (BitVec 64 × Nat)} (x : XFrees rt F.Sap F.R σ d σE dE bl)
    (hb : ∀ b ∈ bl, Foreign (F.callG m2 l2 σ' pp) m b) (hD : ∀ b ∈ bl, b ∉ D)
    (hbR : ∀ b ∈ bl, (∀ q, InRange b.1 b.2 q → ¬ F.Old q) ∨ b ∈ F.rs0) : F.LeftOff rt l2 m2 σ' pp m (bl ++ D) W σE l dE := by
  have h := H.pre
  have hbl : ∀ b ∈ bl, b ∈ σ.live := fun b h' ↦ (w.foreign b (hb b h') (hD b h')).1
  have la : LiveApart σ d := w.rt.2.1
  have keep : ∀ {q}, (d.get? q).isSome → ¬ σ.own q → ¬ callStk F.R F.Sap q → ¬ InRegions bl q → dE.get? q = d.get? q :=
    fun hm ho hs hn ↦ x.keepAt hm ho hs hn
  -- Another live block stays, with its bytes.
  have blk : ∀ {b0}, b0 ∈ σ.live → b0 ∉ bl → b0 ∈ σE.live ∧ ∀ q, InRange b0.1 b0.2 q → dE.get? q = d.get? q :=
    fun {b0} h0 hne ↦ ⟨(x.live b0).mpr ⟨h0, hne⟩, fun q hq ↦
      keep (live_mapped la h0 hq) (not_own_of_live la h0 hq) (fun hs ↦ (w.stk q hs).2.2 ⟨b0, h0, hq⟩)
        fun ⟨b, hb, hin⟩ ↦ hne (live_eq la h0 (hbl b hb) hq hin ▸ hb)⟩
  have pool : 2 ≤ F.T → F.PoolLeftNew σE l dE := fun hT ↦ (w.pool hT).frees h hT la x hbl hbR fun i hi hp hm ↦
    w.lines hT _ (hb _ hm).toOutside i hi hp rfl
  refine
    { rt := x.rt
      threads := w.threads.trans x.threads
      stk := fun q hq ↦ x.off hbl (w.stk q hq)
      scr := fun q hq ↦ x.off hbl (w.scr q hq)
      idle := fun q hq ↦ ?_
      outside := fun b0 h0 hn ↦ ?_
      it := ?_
      fin := ?_
      lines := w.lines
      pool := pool }
  · obtain ⟨e, hm, ho, hl⟩ := w.idle q hq
    exact ⟨fun hw ↦ (keep hm ho (fun hs ↦ hq.notScr (H.callStk_scr hs)) fun ⟨b, hb, hin⟩ ↦ hl ⟨b, hbl b hb, hin⟩).trans (e hw),
      x.off hbl ⟨hm, ho, hl⟩⟩
  · obtain ⟨a1, a2⟩ := w.outside b0 h0 fun hm ↦ hn (List.mem_append_right _ hm)
    have k := blk a1 fun e ↦ hn (List.mem_append_left _ e)
    exact ⟨k.1, fun q hq ho ↦ (k.2 q hq).trans (a2 q hq ho)⟩
  · obtain ⟨hw, ho, hl⟩ := w.it
    have hm : (d.get? F.it).isSome := by
      have := hw.1 0 (by decide)
      rwa [BitVec.add_zero] at this
    have o := x.off hbl ⟨hm, ho, hl⟩
    refine ⟨hw.of_agree fun i hi ↦ ?_, o.2.1, o.2.2⟩
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact keep hm ho (fun hs ↦ h.it_stk (h.callStk_stk hs)) fun ⟨b, hb, hin⟩ ↦ hl ⟨b, hbl b hb, hin⟩
  · obtain ⟨hc, cp, f, g⟩ := w.fin
    refine ⟨hc, cp, fun t ↦ ?_, g⟩
    have ft := f t
    have ne : ∀ b1 ∈ outBlk t (F.callG m2 l2 σ' pp) (hc t) (cp t), b1 ∉ bl := fun b1 h1 e ↦ (ft.other b1 h1).1 (hb b1 e)
    exact
      { out := ft.out.of_agree fun q hq ↦ by
          rcases hq.blk with hq | ⟨b1, h1, hq⟩
          · obtain ⟨ho, hl⟩ := ft.hdr q hq
            exact keep (ft.out.hdrM hq) ho
              (fun hs ↦ (h.rows_firm (t.hdr_rows h.rows.sfNw hq)).1.stk (h.callStk_stk hs))
              fun ⟨b, hb, hin⟩ ↦ hl ⟨b, hbl b hb, hin⟩
          · exact (blk (ft.live b1 h1) (ne b1 h1)).2 q hq
        hdr := fun q hq ↦ (x.off hbl ⟨ft.out.hdrM hq, ft.hdr q hq⟩).2
        live := fun b1 h1 ↦ (blk (ft.live b1 h1) (ne b1 h1)).1
        other := ft.other
        loose := ft.loose
        bufSep := ft.bufSep
        lines := fun hT l' t' b1 h1 i hi hp ↦ by
          have e := lines_eq (pool hT).tls t' hi
          rw [← e] at hp ⊢
          exact ft.lines hT l (w.pool hT).tls b1 h1 i hi hp }

/-- **`LeftOff` across a free** of a block `b` that the append does not own, not freed before. -/
theorem LeftOff.free (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) {b : BitVec 64 × Nat}
    (x : XFree rt F.Sap F.R σ d σE dE b) (hb : Foreign (F.callG m2 l2 σ' pp) m b) (hD : b ∉ D)
    (hbR : (∀ q, InRange b.1 b.2 q → ¬ F.Old q) ∨ b ∈ F.rs0) : F.LeftOff rt l2 m2 σ' pp m (b :: D) W σE l dE := by
  have e : ∀ {P : BitVec 64 × Nat → Prop}, P b → ∀ b' ∈ [b], P b' := fun h b' hb' ↦ List.mem_singleton.mp hb' ▸ h
  exact w.frees H (x.frees w.rt.2.1) (e hb) (e hD) (e (P := fun b ↦ (∀ q, InRange b.1 b.2 q → ¬ F.Old q) ∨ b ∈ F.rs0) hbR)

/-! ## Across a write in the frame -/

/-- **The pool across a write on `run`'s stack.** -/
theorem PoolLeftNew.write (h : F.FinPre rt) (hT : 2 ≤ F.T) (w : F.PoolLeftNew σ l d) (la : LiveApart σ d) (hk : Kept d dE)
    (hs : SameOutside d dE W1) (hW : ∀ q, W1 q → stk F.R F.S q) : F.PoolLeftNew σ l dE := by
  have E := h.pool.entry .xor
  have pm : ∀ {q}, PoolMem F.p F.wp F.T F.d q → dE.get? q = d.get? q := fun {q} hq ↦ hs q fun hw ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (h.stack.low q (hW q hw))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hanw, -, -⟩ := (E.ready.1.2.1 hT).pool
  exact
    { since := w.since.trans (.write hk hanw (fun q hq ↦ pm ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq
        (show poolWorkers + 8 ≤ poolBytes by decide) (by decide))) fun hq ↦ .inr (.inl hq)⟩) fun q ⟨i, _, hi, hx⟩ ↦ by
          rw [w.since.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
          exact hs q fun hw ↦ (E.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))).1 (h.stack.low q (hW q hw)))
      live := w.live
      new := w.new
      idle := w.idle.of_agree fun i hi ↦ pm ⟨hT, .inl (inRange_ofLt hi)⟩
      ro := fun q hq ↦ (hs q fun hw ↦ (E.shared.2.2.2.2.1 hT q hq).1 (h.stack.low q (hW q hw))).trans (w.ro q hq)
      tls := fun i hi ↦ by
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := w.tls i hi
        exact ⟨scratchAt_keep t1 (fun q hq ↦ hs q fun hw ↦ h.cell_stk hi hq (hW q hw))
          fun q hq ↦ hk q (live_mapped la (t2 (linePos hq)) hq), t2, t3, t4, t5, fun q hq ↦ ⟨hk q (t6 q hq).1, (t6 q hq).2⟩, t7⟩ }

/-- A byte of `run`'s stack below the frame or of the frame, after the append. -/
theorem LeftOff.stkOk (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) {q : BitVec 64}
    (hq : callStk F.R F.Sap q ∨ InRange F.R 2448 q) : (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q :=
  hq.elim (w.stk q) fun hq ↦ (w.idle q (H.idle_frame hq)).2

theorem FinPre.frame_stk (h : F.FinPre rt) {q : BitVec 64} (hq : callStk F.R F.Sap q ∨ InRange F.R 2448 q) : stk F.R F.S q :=
  hq.elim h.callStk_stk fun hq ↦ h.stack.frame.win_stk (lo := 0) (n := 2448) (by decide) (by decide) (by
    rw [BitVec.add_zero]; exact hq)

/-- More of the frame may be written. -/
theorem LeftOff.mono (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) (hW : ∀ q, W q → W1 q) : F.LeftOff rt l2 m2 σ' pp m D W1 σ l d :=
  { w with idle := fun q hq ↦ ⟨fun hw ↦ (w.idle q hq).1 fun h ↦ hw (hW q h), (w.idle q hq).2⟩ }

/-- **`LeftOff` across a write `W1`** on the stack below the frame and in the frame's bytes `W`. -/
theorem LeftOff.write (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) (hk : Kept d dE)
    (hs : SameOutside d dE W1) (hW : ∀ q, W1 q → callStk F.R F.Sap q ∨ (InRange F.R 2448 q ∧ W q)) :
    F.LeftOff rt l2 m2 σ' pp m D W σ l dE := by
  have h := H.pre
  have la : LiveApart σ d := w.rt.2.1
  have hW' : ∀ q, W1 q → callStk F.R F.Sap q ∨ InRange F.R 2448 q := fun q hq ↦ (hW q hq).imp_right And.left
  have ok : ∀ q, W1 q → _ := fun q hq ↦ w.stkOk H (hW' q hq)
  have off : ∀ {q}, InLive σ q → dE.get? q = d.get? q := fun {q} hq ↦ hs q fun hw ↦ (ok q hw).2.2 hq
  have pool : 2 ≤ F.T → F.PoolLeftNew σ l dE := fun hT ↦ (w.pool hT).write h hT la hk hs fun q hq ↦ h.frame_stk (hW' q hq)
  refine
    { rt := RtAt.of_same w.rt hk hs (fun q hq ↦ (ok q hq).2.1) fun l hl i hi hq ↦
        (h.stk_off (h.frame_stk (hW' _ hq))).2.2.1 l hl i hi (BarFix.self _)
      threads := w.threads
      stk := fun q hq ↦ ⟨hk q (w.stk q hq).1, (w.stk q hq).2⟩
      scr := fun q hq ↦ ⟨hk q (w.scr q hq).1, (w.scr q hq).2⟩
      idle := fun q hq ↦ ⟨fun hw ↦ (hs q fun h1 ↦ ?_).trans ((w.idle q hq).1 hw), hk q (w.idle q hq).2.1, (w.idle q hq).2.2⟩
      outside := fun b hb hD ↦ ⟨(w.outside b hb hD).1, fun q hq ho ↦ (off ⟨b, (w.outside b hb hD).1, hq⟩).trans
        ((w.outside b hb hD).2 q hq ho)⟩
      it := ⟨w.it.1.of_agree fun i hi ↦ hs _ fun h1 ↦ ?_, w.it.2⟩
      fin := ?_
      lines := w.lines
      pool := pool }
  · rcases hW q h1 with h1 | h1
    · exact hq.notScr (H.callStk_scr h1)
    · exact hw h1.2
  · obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero] at h1
    exact h.it_stk (h.frame_stk (hW' _ h1))
  · obtain ⟨hc, cp, f, g⟩ := w.fin
    refine ⟨hc, cp, fun t ↦ ?_, g⟩
    have ft := f t
    exact
      { out := ft.out.of_agree fun q hq ↦ by
          rcases hq.blk with hq | ⟨b1, h1, hq⟩
          · exact hs q fun h1 ↦ (h.rows_firm (t.hdr_rows h.rows.sfNw hq)).1.stk (h.frame_stk (hW' q h1))
          · exact off ⟨b1, ft.live b1 h1, hq⟩
        hdr := ft.hdr
        live := ft.live
        other := ft.other
        loose := ft.loose
        bufSep := ft.bufSep
        lines := fun hT l' t' b1 h1 i hi hp ↦ by
          have e := lines_eq (pool hT).tls t' hi
          rw [← e] at hp ⊢
          exact ft.lines hT l (w.pool hT).tls b1 h1 i hi hp }

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.five_of_lockFree
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.frameW
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.steps_foreign
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.buf_foreign
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.left
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.PoolLeftNew.frees
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.frees
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.write
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.free
