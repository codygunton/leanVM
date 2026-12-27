module

public import ProverX64V3Clmul.Pool.FinishCall.AppendIdle
public import ProverX64V3Clmul.Trace.Append.Body.Ret

/-!
# What is left after `RowSet::append`'s call in `finish`, kept across each later free (x86-64)

`Left`: from `RowSet::append`'s return on, memory against the call's entry `m`. Each byte that the call does not touch (`Idle`,
so `run`'s frame) is as at the call; each block that the call does not own (`Foreign`) is live with its bytes, but the blocks `D`
freed since; the six tables hold what the append left (`TabFin`); the runtime is in place and the pool is between two dispatches,
in the terms of `finish`'s own start `L567` (`PoolLeft`), which is what the next dispatch asks (`EntryOk.later`).

`Here.left` gives it at the return (`AppendRet`), and `Left.free` keeps it across a `free` of a `Foreign` block. The blocks that
`finish` frees are such blocks: the parts' array (`Here.pp_foreign`) and the count pass's buffer (`Here.buf_foreign`). So is
`steps`' block (`Here.steps_foreign`), which `finish` has grown and which stays.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl InLive not_own_of_live isSome_not_isNone)
open ProverX64V3Clmul.Trace.Append.Body (Idle Foreign OutAt TabFin XFree outBlk AppendRet LockFree PoolWayFree lines_eq tls_free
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

/-- **After `RowSet::append`'s call `m`**, the blocks `D` freed since: the runtime at `σ`, the lines `l`, memory `d`. -/
structure Left (F : FinG) (rt : Runtime) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (σ' : RtState) (pp : BitVec 64)
    (m : MachineData) (D : List (BitVec 64 × Nat)) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  rt : RtAt rt σ d
  threads : SameThreads σ' σ
  stk : ∀ q, callStk F.R F.Sap q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  idle : ∀ q, Idle F.Sap (F.callG m2 l2 σ' pp) m q → d.get? q = m.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InLive σ q
  foreign : ∀ b, Foreign (F.callG m2 l2 σ' pp) m b → b ∉ D → b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q
  it : WordAt d F.it 1 0 ∧ ¬ σ.own F.it ∧ ¬ InLive σ F.it
  fin : ∃ (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64), (∀ t, TabFin t 6 (F.callG m2 l2 σ' pp) m σ d (hc t) (cp t)) ∧
    ∀ t t' : Tbl, t ≠ t' → ∀ b ∈ outBlk t (F.callG m2 l2 σ' pp) (hc t) (cp t),
      b ∉ outBlk t' (F.callG m2 l2 σ' pp) (hc t') (cp t')
  lines : 2 ≤ F.T → ∀ b, Foreign (F.callG m2 l2 σ' pp) m b → ∀ i < F.T, 0 < (l i).2 → lineBlock (l i) ≠ b
  pool : 2 ≤ F.T → F.PoolLeft σ l d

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
theorem Here.poolLeft (hT : 2 ≤ F.T) (wf : PoolWayFree rt (F.callG m2 l2 σ' pp) m σ l d) : F.PoolLeft σ l d := by
  have w := wf.way
  refine
    { since := CallSince.trans' (H.since hT) w.since fun q hq ↦ H.regs_loose hq
      live := fun b0 h0 hn hr ↦ ?_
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

/-- **`Left` at `RowSet::append`'s return.** -/
theorem Here.left {st : MachineState} (r : AppendRet rt F.Sap (F.callG m2 l2 σ' pp) m σ l st) :
    F.Left rt l2 m2 σ' pp m [] σ l st.data.dmem where
  rt := r.rtAt
  threads := r.threads
  stk := fun q hq ↦ r.stk q (H.callStk_scr hq)
  idle := r.out.idle
  foreign := fun b hb _ ↦ ⟨(r.out.foreign b hb).1, (r.out.foreign b hb).2.1⟩
  it := r.it
  fin := by
    have h6 : ∀ t : Tbl, t.idx < 6 := fun t ↦ Nat.lt_succ_of_le t.idx_le
    obtain ⟨hc, cp, f, g⟩ := r.out.fin
    exact ⟨hc, cp, fun t ↦ f t (h6 t), fun t t' ↦ g t t' (h6 t) (h6 t')⟩
  lines := fun hT b hb ↦ (r.out.foreign b hb).2.2 hT l (r.way hT).1.way.tls
  pool := fun hT ↦ H.poolLeft hT (r.way hT).1

end

/-! ## Across a free -/

/-- **The pool across a free** of a live block that is no line, made of bytes that `L567` did not have as its own, or one of the
blocks `rs0`. -/
theorem PoolLeft.free (h : F.FinPre rt) (hT : 2 ≤ F.T) (w : F.PoolLeft σ l d) (la : LiveApart σ d) {b : BitVec 64 × Nat}
    (x : XFree rt F.Sap F.R σ d σE dE b) (hbl : b ∈ σ.live) (hbR : (∀ q, InRange b.1 b.2 q → ¬ F.Old q) ∨ b ∈ F.rs0)
    (hlb : ∀ i < F.T, 0 < (l i).2 → lineBlock (l i) ≠ b) : F.PoolLeft σE l dE := by
  have E := h.pool.entry .xor
  have Fct := since_facts hT E w.since w.live
  have steps0 : ∀ {r}, r ∈ F.h0.block 200 → r ∈ F.rs0 := fun hs ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_left _ hs)))
  have hbL : ∀ q, InRange b.1 b.2 q → Loose F.σ F.T F.lines F.rs0 F.d q := fun q hq ↦ by
    rcases hbR with hO | hr
    · by_cases hs : InRegions (F.h0.block 200) q
      · obtain ⟨r, hr, hin⟩ := hs
        exact .inr ⟨r, steps0 hr, hin⟩
      · exact .inl (Classical.byContradiction fun hn ↦ hO q hq ⟨hn, hs⟩)
    · exact .inr ⟨b, hr, hq⟩
  -- A byte that is not the free's.
  have keep : ∀ {q}, (F.d.get? q).isSome → ¬ scratchRet F.m0 F.S0 q → ¬ F.σ.own q →
      ¬ ProverAsm.Statement.Commit.X64.InRegions (F.sc.regions F.T) q →
      ¬ ProverAsm.Statement.Commit.X64.InRegions F.rs0 q → (d.get? q).isSome → ¬ σ.own q → dE.get? q = d.get? q :=
    fun {q} hm hs ho hl hr hm' ho' ↦ (x.keepAt hm' ho' (fun hc ↦ hs (h.stack.low q (h.callStk_stk hc))) fun hin ↦ by
      rcases hbR with hO | hb
      · exact hO _ hin (h.clean hm hs ho hl hr).1
      · exact hr ⟨b, hb, hin⟩).1
  have pm : ∀ {q}, PoolMem F.p F.wp F.T F.d q → dE.get? q = d.get? q := fun {q} hq ↦ by
    have hq' : PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q := .inl (.inl hq)
    have hm := E.poolBytes_mapped hT hq'
    have a := Fct.shared q hq' hm
    obtain ⟨h1, h2, -, h4⟩ := E.shared.2.2.2.1 q hq'
    exact keep hm h1 h2 (fun ⟨r, hr, hi⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hi⟩)
      (fun ⟨r, hr, hi⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hi⟩) a.2.2 a.1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hanw, -, -⟩ := (E.ready.1.2.1 hT).pool
  exact
    { since := CallSince.trans' (rs' := [b]) w.since
        (.of_agree (fun q hn hm ↦ x.kept q (fun h' ↦ hn (h'.elim (fun ho ↦ .inl (.inl ho))
            fun hin ↦ .inr ⟨b, List.mem_singleton_self _, hin⟩)) hm)
          (fun q hq ↦ by
            rcases x.own q hq with h1 | h1 | h1
            · exact .inl (.inl h1)
            · exact .inl (.inr (.inl h1))
            · exact .inr ⟨b, List.mem_singleton_self _, h1⟩)
          (fun w' hw _ h' ↦ .inl (.inr (.inr ⟨w', hw, h'⟩))) x.threads hanw
          fun q hq ↦ pm ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide)
            (by decide))) fun hq ↦ .inr (.inl hq)⟩)
        fun q ⟨r, hr, hin⟩ ↦ by
          rw [List.mem_singleton] at hr
          subst hr
          exact hbL q hin
      live := fun b0 h0 hn hr ↦ by
        rw [x.live]
        refine (List.mem_erase_of_ne fun e ↦ ?_).mpr (w.live b0 h0 hn hr)
        rcases hbR with hO | hb
        · have hq := inRange_first (h.live.2.2 b0 h0).2.2.2.2.1
          exact hO _ (e ▸ hq) (h.blk_old h0 hn (fun hs ↦ hr (steps0 hs)) hq)
        · exact hr (e ▸ hb)
      idle := w.idle.of_agree fun i hi ↦ pm ⟨hT, .inl (inRange_ofLt hi)⟩
      ro := fun q hq ↦ by
        obtain ⟨h1, h2, -, h4, -⟩ := E.shared.2.2.2.2.1 hT q hq
        have a := Fct.ro q hq
        exact (keep ((E.shared.2.2.2.2.2 hT).1 q (.inr hq)) h1 h2 h4 (E.ro hT q hq) a.2.2 a.1.1).trans (w.ro q hq)
      tls := tls_free w.tls la x hbl hlb fun i hi q hq hs ↦ h.cell_stk hi hq (h.callStk_stk hs) }

/-- **`Left` across a free** of a block `b` that the call does not own, not freed before. -/
theorem Left.free (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (w : F.Left rt l2 m2 σ' pp m D σ l d) {b : BitVec 64 × Nat}
    (x : XFree rt F.Sap F.R σ d σE dE b) (hb : Foreign (F.callG m2 l2 σ' pp) m b) (hD : b ∉ D)
    (hbR : (∀ q, InRange b.1 b.2 q → ¬ F.Old q) ∨ b ∈ F.rs0) : F.Left rt l2 m2 σ' pp m (b :: D) σE l dE := by
  have h := H.pre
  have hbl := (w.foreign b hb hD).1
  have la : LiveApart σ d := w.rt.2.1
  have keep : ∀ {q}, (d.get? q).isSome → ¬ σ.own q → ¬ callStk F.R F.Sap q → ¬ InRange b.1 b.2 q → dE.get? q = d.get? q :=
    fun hm ho hs hn ↦ (x.keepAt hm ho hs hn).1
  -- A live block but `b` stays, with its bytes.
  have blk : ∀ {b0}, b0 ∈ σ.live → b0 ≠ b → b0 ∈ σE.live ∧ ∀ q, InRange b0.1 b0.2 q → dE.get? q = d.get? q :=
    fun {b0} h0 hne ↦ ⟨by rw [x.live]; exact (List.mem_erase_of_ne hne).mpr h0, fun q hq ↦
      keep (live_mapped la h0 hq) (not_own_of_live la h0 hq) (fun hs ↦ (w.stk q hs).2.2 ⟨b0, h0, hq⟩)
        fun hin ↦ hne (live_eq la h0 hbl hq hin)⟩
  have pool : 2 ≤ F.T → F.PoolLeft σE l dE := fun hT ↦ (w.pool hT).free h hT la x hbl hbR (w.lines hT b hb)
  refine
    { rt := x.rt
      threads := w.threads.trans x.threads
      stk := fun q hq ↦ x.off hbl (w.stk q hq)
      idle := fun q hq ↦ ?_
      foreign := fun b0 h0 hn ↦ ?_
      it := ?_
      fin := ?_
      lines := w.lines
      pool := pool }
  · obtain ⟨e, ho, hl⟩ := w.idle q hq
    have hm : (d.get? q).isSome := by rw [e]; exact hq.mapped
    have o := x.off hbl ⟨hm, ho, hl⟩
    exact ⟨(keep hm ho (fun hs ↦ hq.notScr (H.callStk_scr hs)) fun hin ↦ hl ⟨b, hbl, hin⟩).trans e, o.2.1, o.2.2⟩
  · obtain ⟨a1, a2⟩ := w.foreign b0 h0 fun hm ↦ hn (List.mem_cons_of_mem _ hm)
    have k := blk a1 fun e ↦ hn (by rw [e]; exact List.mem_cons_self)
    exact ⟨k.1, fun q hq ↦ (k.2 q hq).trans (a2 q hq)⟩
  · obtain ⟨hw, ho, hl⟩ := w.it
    have hm : (d.get? F.it).isSome := by
      have := hw.1 0 (by decide)
      rwa [BitVec.add_zero] at this
    have o := x.off hbl ⟨hm, ho, hl⟩
    refine ⟨hw.of_agree fun i hi ↦ ?_, o.2.1, o.2.2⟩
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact keep hm ho (fun hs ↦ h.it_stk (h.callStk_stk hs)) fun hin ↦ hl ⟨b, hbl, hin⟩
  · obtain ⟨hc, cp, f, g⟩ := w.fin
    refine ⟨hc, cp, fun t ↦ ?_, g⟩
    have ft := f t
    have ne : ∀ b1 ∈ outBlk t (F.callG m2 l2 σ' pp) (hc t) (cp t), b1 ≠ b := fun b1 h1 e ↦ (ft.other b1 h1).1 (e ▸ hb)
    exact
      { out := ft.out.of_agree fun q hq ↦ by
          rcases hq.blk with hq | ⟨b1, h1, hq⟩
          · obtain ⟨ho, hl⟩ := ft.hdr q hq
            exact keep (ft.out.hdrM hq) ho
              (fun hs ↦ (h.rows_firm (t.hdr_rows h.rows.sfNw hq)).1.stk (h.callStk_stk hs)) fun hin ↦ hl ⟨b, hbl, hin⟩
          · exact (blk (ft.live b1 h1) (ne b1 h1)).2 q hq
        hdr := fun q hq ↦ (x.off hbl ⟨ft.out.hdrM hq, ft.hdr q hq⟩).2
        live := fun b1 h1 ↦ (blk (ft.live b1 h1) (ne b1 h1)).1
        other := ft.other
        loose := ft.loose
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
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.PoolLeft.free
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Left.free
