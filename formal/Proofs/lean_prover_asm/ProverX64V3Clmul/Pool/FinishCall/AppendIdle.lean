module

public import ProverX64V3Clmul.Pool.FinishCall.AppendCall
public import ProverX64V3Clmul.Trace.Append.Body.Out

/-!
# What `RowSet::append` leaves of its caller's memory in `finish` (x86-64)

At `RowSet::append`'s call in `finish` (`Here`), every byte of `run`'s frame is one that the call does not touch
(`Here.idle_frame`: `Idle`), and every block that the outputs and their sources lie in is one of the blocks that the call keeps
(`mem_callBp`: `CallG.Bp`), so each output's `RowSet` words are (`Here.out_bp`). `Here.frame_kept` is what `OutAt` then says: the
frame, whole, is as at the call.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl InLive)
open ProverX64V3Clmul.Trace.Append.Body (Idle OutAt)

public section

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ2 σ' σ : RtState} {l2 : Nat → BitVec 64 × Nat} {m2 d1 dS d : DataMem}
  {hh : VecHdr} {pp : BitVec 64} {m1 : MachineData}

/-- **`run`'s frame is `Idle` for `RowSet::append`'s call**: each of its 2448 bytes from `R` on. -/
theorem Here.idle_frame (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m1) {q : BitVec 64} (hq : InRange F.R 2448 q) :
    Idle F.Sap (F.callG m2 l2 σ' pp) m1 q := by
  have h := H.pre
  have hlo := h.stack.frame.lo
  have hhi := h.stack.frame.hi
  have hsap := h.stack.sap
  have hs : stk F.R F.S q := by
    unfold stk
    unfold InRange at hq ⊢
    bv_omega
  have old : F.Old q := ⟨h.stk_old hs, h.stk_steps hs⟩
  refine ⟨H.mapped old, H.not_own old, H.not_live old (h.stack.noLive q hs), fun hr ↦ ?_,
    fun tb hh ↦ (h.rows_firm (tb.hdr_rows h.rows.sfNw hh)).1.stk hs, fun hi ↦ h.it_stk ?_, fun hT hl ↦ ?_⟩
  · unfold scratchRet at hr
    rw [show rspOf m1 = F.R - 8#64 from H.cm.rsp] at hr
    unfold InRange at hr hq
    bv_omega
  · have e : q = F.it := BarFix.one hi
    exact e ▸ hs
  · refine (((h.pool.entry .xor).shared).2.2.2.1 q (.inr ?_)).1 (h.stack.low q hs)
    rcases lateMem_same H.threads hl with hl | ⟨i, -, hi, hw⟩
    · exact .inr ⟨hT, hl⟩
    · exact .inl ⟨i, hi, .inr hw⟩

omit [Kraken.Labels] in
/-- A block of the outputs or of their sources is one that the call keeps. -/
theorem mem_callBp {b : BitVec 64 × Nat} (hb : b ∈ F.A.Bs) : b ∈ F.A.Bp pp F.L := List.mem_append_right _ hb

/-- **Each output's `RowSet` words lie in a block that the call keeps.** -/
theorem Here.out_bp (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m1) (tb : Tbl) {j : Nat} (hj : j < F.L) :
    ∃ b ∈ (F.callG m2 l2 σ' pp).Bp, InBlock b (outA F.base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 16 :=
  (H.pre.blks.rsB tb j hj).imp fun _ h ↦ ⟨mem_callBp h.1, h.2⟩

/-- **`run`'s frame after any number of the tables**: as at the call, not the runtime's, in no live block. -/
theorem Here.frame_kept (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m1) {n : Nat}
    (o : OutAt n F.Sap (F.callG m2 l2 σ' pp) m1 σ d) {q : BitVec 64} (hq : InRange F.R 2448 q) :
    d.get? q = m1.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InLive σ q := o.idle q (H.idle_frame hq)

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.idle_frame
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.out_bp
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.frame_kept
