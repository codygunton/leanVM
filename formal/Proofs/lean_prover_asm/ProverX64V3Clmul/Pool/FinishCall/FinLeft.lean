module

public import ProverX64V3Clmul.Pool.FinishCall.LeftFrom
public import ProverX64V3Clmul.Pool.FinishCall.FinHole

/-!
# The state after `finish`, against its start (x86-64)

`FinLeft`: what the end of the outputs' drops (`finish_to_drops_hole`) says of each byte and each live block against `finish`'s start, with no name of a
state between. `LeftOff.finLeft` gives it from the end's `LeftOff`, `FinLeft.unhole` takes the hole's bytes out of the runtime's.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace.Append (Tbl InLive not_own_of_live)
open ProverX64V3Clmul.Trace.Append.Body (Idle Foreign)
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

namespace FinG

@[expose] public section

/-- **The state after `finish`** (memory `d`, the runtime at `σE`) **against its start `F`**: each live block that is not in `rs0` is live, and the outputs'
array; a byte that is
not `Mine` stays mapped, is not the runtime's and is in no new live block; memory is the same but at `Wrote` bytes; `steps`' header, `IN_TASK` and the
`RowSet`'s header stay data memory in no live block, `IN_TASK` clear; the kept bytes of `run`'s frame hold what they held, but the outputs' count. -/
structure FinLeft [Kraken.Labels] (F : FinG) (σE : RtState) (d : DataMem) : Prop where
  live0 : ∀ b ∈ F.σ.live, b ∉ F.rs0 → b ∈ σE.live
  arr : (F.base, 584 * F.L) ∈ σE.live
  off : ∀ q, ¬ F.Mine q → (d.get? q).isSome ∧ ¬ σE.own q ∧ ∀ b ∈ σE.live, InRange b.1 b.2 q → b ∈ F.σ.live
  same : ∀ q, ¬ F.Wrote q → d.get? q = F.d.get? q
  hdrs : ∀ q, InRange F.sv 24 q ∨ InRange F.it 1 q ∨ InRange F.rows 192 q → (d.get? q).isSome ∧ ¬ σE.own q ∧ ¬ InLive σE q
  clear : WordAt d F.it 1 0
  frame : ∀ o, FinKept o → ¬ (16 ≤ o ∧ o < 24) →
    d.get? (F.R + BitVec.ofNat 64 o) = F.d.get? (F.R + BitVec.ofNat 64 o)
  threads : SameThreads F.σ σE
  /-- The workers' scratches hold the same lines. -/
  cells : ∀ i < F.T, ScratchAt d (scratchCell (F.tbs i) F.off) (F.lines i)
  /-- The pool is between two dispatches. -/
  pool : 2 ≤ F.T → CallSince F.T F.p F.wp F.rs0 F.σ F.lines F.d σE F.lines d ∧ PoolIdle F.p F.wp F.T d

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ1 σ2 σ' σ : RtState} {l1 l2 l : Nat → BitVec 64 × Nat}
  {m1 m2 d1 dS d : DataMem} {hh : VecHdr} {pp b : BitVec 64} {m : MachineData} {obl : Nat → List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
theorem finKept_lt {o : Nat} (h : FinKept o) : o < 2448 := by
  unfold FinKept at h
  omega

/-- **A live block of `Still` bytes**, no line, none of `steps`' or the `RowSet`'s, is one that the call does not own. -/
theorem Here.foreign_still (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (hL : F.SameLines l2) {b0 : BitVec 64 × Nat} (h0 : b0 ∈ F.σ.live)
    (hs : b0 ∉ F.h0.block 200) (hr : b0 ∉ F.A.sfBlks) (hn : ∀ i < F.T, b0 ≠ lineBlock (F.lines i))
    (hS : 2 ≤ F.T → ∀ q, InRange b0.1 b0.2 q → F.Still q) : Foreign (F.callG m2 l2 σ' pp) m b0 where
  live := H.blk_live h0 hn hs
  notSf := hr
  pool := fun hT q hq ↦ by
    obtain ⟨p1, p2⟩ := (hS hT q hq).pool hT
    exact ⟨fun h1 ↦ (poolMem_since (sc := F.sc) (m := F.m0) hT (H.since hT) h1).elim p1 fun h ↦ p2 (.inl h),
      fun h1 ↦ p2 (lateMem_same H.threads h1)⟩
  line := fun _ i hi _ e ↦ hn i hi (by rw [← hL i hi]; exact e.symm)

/-- **The frame at `RowSet::append`'s entry** is as after the passes. -/
theorem Here.frame2 (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) {o : Nat} (ho : o < 2448) :
    m.dmem.get? (F.R + BitVec.ofNat 64 o) = m2.get? (F.R + BitVec.ofNat 64 o) := by
  have h := H.pre
  have hF := h.stack.frame
  have hin : InRange F.R 2448 (F.R + BitVec.ofNat 64 o) := inRange_ofLt ho
  have hs : stk F.R F.S (F.R + BitVec.ofNat 64 o) := h.frame_stk (.inr hin)
  have hw := not_wakeSt_off hF (Nat.le_refl F.S) ho
  refine ((H.cm.same _ fun hr ↦ hw (wakeSt_of_ret hF le_rfl hr)).trans (H.cm.sm.same _ ?_)).trans
    (H.s1 _ fun h1 ↦ h.it_stk (BarFix.one h1 ▸ hs))
  rintro (hb | hb | hb)
  · exact H.not_born ⟨h.stk_old hs, h.stk_steps hs⟩ hb
  · exact (h.steps.svOff _ hb).1.stk hs
  · exact hw hb

/-- **`FinLeft` at the end of the outputs' drops.** -/
theorem LeftOff.finLeft (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b)
    (o : F.OutsHeap obl) (e : F.FinEntry) (w : F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σ l d) (hL : F.SameLines l2) :
    F.FinLeft σ d := by
  have h := H.pre
  have hin : ∀ {q}, F.cntW q → InRange F.R 2448 q := fun {q} hq ↦ by
    have := BarFix.sub (a := F.R) (N := 2448) (k := 16) hq (by decide) (by decide)
    exact this
  have hW : ∀ q, F.cntW q → FinishCall.stk F.R F.S q := fun q hq ↦ h.frame_stk (.inr (hin hq))
  refine
    { live0 := fun b0 h0 hr ↦ w.live0 H hF hC o hW hL h0 hr
      arr := by
        have hB := List.mem_append_right F.A.sfBlks o.base_mem
        obtain ⟨n1, n2⟩ := H.not_freed hF hC o (h.blks.live _ hB) (h.blks.steps _ hB) (h.blks.lines _ hB)
        exact (w.foreign _ (H.foreign_still hL (h.blks.live _ hB) (h.blks.steps _ hB) (h.blks.bsOther _ o.base_mem) (h.blks.lines _ hB)
          fun _ q hq ↦ (h.blk_still hB hq).1) fun hd ↦ (mem_dropped o hd).elim (fun h1 ↦ h1.2 rfl) fun h1 ↦ h1.elim n1 n2).1
      off := fun q hq ↦ w.off H hF hC o hW hL hq
      same := fun q hq ↦ w.same0 H hF hC o hW hL hq
      hdrs := ?_
      clear := w.it.1
      frame := fun k hk hn ↦ ?_
      threads := H.threads.trans w.threads
      cells := fun i hi ↦ by
        have h1 := (H.after.tls i hi).1
        rw [hL i hi] at h1
        exact scratchAt_keep h1 (fun q hq ↦ w.cell_same H hW hi hq) fun q hq ↦
          live_mapped w.rt.2.1 (w.line_live H hC o hW hL hi (linePos hq)) hq
      pool := fun hT ↦ by
        have S := (w.pool hT).since
        exact ⟨{ S with lines := fun i hi q hq ↦ S.lines i hi q (by rw [w.sameLines H hW hL hT i hi]; exact hq) }, (w.pool hT).idle⟩ }
  · rintro q (hq | hq | hq)
    · obtain ⟨hS, -, hs⟩ := h.steps.svOff q hq
      have old : F.Old q := ⟨hS.notRt, hs⟩
      exact (w.idle q
        { mapped := H.mapped old
          notOwn := H.not_own old
          notLive := H.not_live old (e.svLive q hq)
          notScr := fun h1 ↦ hS.stk (H.scr_stk h1)
          notHdr := fun tb h1 ↦ (h.rows_firm (tb.hdr_rows h.rows.sfNw h1)).1.sv hq
          notIt := hS.it
          notLate := fun hT h1 ↦ (hS.pool hT).2 (lateMem_same H.threads h1) }).2
    · obtain rfl := BarFix.one hq
      have := w.it.1.1 0 (by decide)
      rw [BitVec.add_zero] at this
      exact ⟨this, w.it.2⟩
    · -- a byte of the six tables' words
      have hq' : (q - F.rows).toNat < 192 := hq
      obtain ⟨t, ht⟩ := tbl_of_idx (show (q - F.rows).toNat / 32 < 6 by omega)
      obtain ⟨hc, cp, f, -⟩ := w.fin
      have hH : (F.callG m2 l2 σ' pp).Hdr t q := by
        have eq : q = F.rows + BitVec.ofNat 64 t.H + BitVec.ofNat 64 ((q - F.rows).toNat % 32) := by
          rw [add_ofNat_add_ofNat, show t.H = 32 * t.idx from rfl, ht,
            show 32 * ((q - F.rows).toNat / 32) + (q - F.rows).toNat % 32 = (q - F.rows).toNat by omega, addr_of_sub']
        show InRange (F.rows + BitVec.ofNat 64 t.H) 32 q
        rw [eq]
        exact inRange_ofLt (by omega)
      exact ⟨(f t).out.hdrM hH, (f t).hdr q hH⟩
  · have hk' := finKept_lt hk
    have hq : InRange F.R 2448 (F.R + BitVec.ofNat 64 k) := inRange_ofLt hk'
    refine ((w.idle _ (H.idle_frame hq)).1 fun hc ↦ hn ?_).trans ((H.frame2 hk').trans (H.after.frame k hk))
    have hc : (F.R + BitVec.ofNat 64 k - (F.R + BitVec.ofNat 64 16)).toNat < 8 := hc
    have e1 := h.stack.frame.off_toNat hk'
    have e2 := h.stack.frame.off_toNat (o := 16) (by decide)
    have := h.stack.frame.hi
    rw [BitVec.toNat_sub, e1, e2] at hc
    omega

omit [Kraken.Labels] in
theorem own_unhole {σ0 : RtState} {d0 : DataMem} {q : BitVec 64} (h : ¬ (withHole σ0 d0).own q) : ¬ σ0.own q := fun h1 ↦ h (.inl h1)

theorem mine_hole {q : BitVec 64} (h : (F.holed F.d).Mine q) : F.Mine q := by
  rcases h with h | h | h
  · exact h.elim .inl fun h ↦ .inr (.inl h.2)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

omit [Kraken.Labels] in
theorem loose_hole {rs : List (BitVec 64 × Nat)} {q : BitVec 64} (h : Loose (withHole F.σ F.d) F.T F.lines rs F.d q) : Loose F.σ F.T F.lines rs F.d q := by
  rcases h with (h | h | h) | h
  · exact h.elim (fun h ↦ .inl (.inl h)) fun h ↦ .inl (.inr (.inl h.2))
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · exact .inr h

/-- **`FinLeft` without the hole's bytes.** -/
theorem FinLeft.unhole {σE : RtState} (h : (F.holed F.d).FinLeft (withHole σE F.d) d) : F.FinLeft σE d where
  live0 := h.live0
  arr := h.arr
  off q hq := have h1 := h.off q fun h2 ↦ hq (mine_hole h2); ⟨h1.1, own_unhole h1.2.1, h1.2.2⟩
  same q hq := h.same q fun h2 ↦ hq (h2.imp_left mine_hole)
  hdrs q hq := have h1 := h.hdrs q hq; ⟨h1.1, own_unhole h1.2.1, h1.2.2⟩
  clear := h.clear
  frame := h.frame
  threads := h.threads
  cells := h.cells
  pool hT := by
    obtain ⟨S, I⟩ := h.pool hT
    exact ⟨{ kept := fun q hq hm ↦ S.kept q (fun h1 ↦ hq (loose_hole h1)) hm
             own := fun q ho ↦ loose_hole (S.own q (.inl ho))
             lines := fun i hi q hq ↦ loose_hole (S.lines i hi q hq)
             threads := S.threads
             workers := S.workers
             started := S.started
             ids := S.ids }, I⟩

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.foreign_still
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.finLeft
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.FinLeft.unhole
