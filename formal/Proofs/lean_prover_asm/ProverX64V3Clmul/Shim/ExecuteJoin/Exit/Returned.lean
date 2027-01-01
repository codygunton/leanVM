import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Process
import ProverX64V3Clmul.Shim.Drop.Compiled.Spec
import ProverAsm.Heavy

/-!
# `Returned` from what the entry's own code writes and gives back (x86-64)

**`returned`**: from a state after `cpu::execute::execute` (`After`), a run that writes only the stack below the return address and the output (`Out`), and that gives back blocks of this call, ends as `Returned` says. So each end of the entry's own code needs only its `Frame`.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Execute.ExecOnce (execOnly KeptByte KeptState CallerKeeps)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.KeccakGkr (InBlocks eraseAll mem_eraseAll)
open ProverX64V3Clmul.Shim.Drop.Compiled (mem_eraseAll_nodup live_distinct)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call Free Returned AtExecute shared vocab)

section
variable [Host] {c : Call} {q : BitVec 64}

/-- **What the entry's own code may write**: the stack below the return address, and the output that `Returned` names. -/
def Out (c : Call) (q : BitVec 64) : Prop := OutRegion (reg c.m .rsi) c.buf c.cap 8 q ∨ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q

omit [Host] in
theorem out_obj (h : Out c q) : Obj c q := by
  rcases h with (h | h) | h
  · refine .inr (.inl ?_)
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists h
    rw [ProverAsm.Statement.at', ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (show 16 + i < 32 by omega)
  · exact .inr (.inr h)
  · exact .inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

/-- A byte of a static or of a word of the thread, at a state of the process. -/
theorem state_img {σ : RtState} {M : BitVec 64 → Prop} {t : Option GPowHdr} {d : MachineData} (K : KeptState σ c.tb c.off M t d) (h : InRegions (imgAll c) q) :
    (d.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨r, hr, hx⟩ := h
  exact ⟨BarFix.mapped (K.image r hr).1 hx, (K.image r hr).2 q hx⟩

omit [Host] in
/-- A byte of a live block. -/
theorem live_byte {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b : HeapBlock} (hb : b ∈ σ.live) (hq : InRange b.1 b.2 q) : (d.get? q).isSome ∧ ¬ σ.own q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
  exact ⟨(h.2.2 b hb).1 i hi, h.1 b hb i hi⟩

/-- **A kept byte is the program's data memory.** -/
theorem keptByte_at {σ : RtState} {M : BitVec 64 → Prop} {t : Option GPowHdr} {d : MachineData} (K : KeptState σ c.tb c.off M t d) (hl : LiveApart σ d.dmem) (h : KeptByte σ c.tb M t q) : (d.dmem.get? q).isSome ∧ ¬ σ.own q := by
  rcases h with (h | ⟨b, hb, -, h⟩) | h
  · rcases h with h | h
    · exact ⟨K.map q h, (K.safe q h).1⟩
    · rcases table_facts (tb := c.tb) (m := d) K.table h with h | ⟨b, hb, h⟩
      · have h' : InRegions (imgAll c) q := by
          obtain ⟨r, hr, hx⟩ := h
          refine ⟨r, ?_, hx⟩
          rw [imgAll, List.append_assoc]
          exact List.mem_append_right _ hr
        exact ⟨(state_img K h').1, (state_img K h').2.1⟩
      · exact live_byte hl hb h
  · exact live_byte hl hb h
  · exact ⟨(state_img K h).1, (state_img K h).2.1⟩

variable {k : Nat} {σ σ1 σ2 : RtState} {M : BitVec 64 → Prop} {t : Option GPowHdr} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m2 : MachineData} {H' : BitVec 64 → Prop} {d out : MachineData}

/-- **What the process has at the return.** `ds`: the blocks that the entry's own code gave back. One can be a block of the entry's with kept memory, as the pool can give such a block back and the run can get it again. -/
theorem returned (B : After c k σ M t p bl m2 σ1 H' d) {ds : List HeapBlock} (F : KeccakGkr.Frame c.rt σ1 σ2 (Out c) (InBlocks ds) d out) (hlive : σ2.live = eraseAll ds σ1.live) (hh : HoleKept d out)
    (hds : ∀ b ∈ ds, b ∈ σ1.live ∧ (b ∈ c.σ.live → Meets (fun p ↦ c.M p ∨ TableMem c.t p) b) ∧ ¬ Meets H' b ∧ ∀ q, InRange b.1 b.2 q → Free c q) (hdf : out.df = false) (hsaved : ∀ r, calleeSaved r = true → reg out r = reg c.m r) : Returned c out := by
  have hc := B.legal
  have A := B.at_
  obtain ⟨M1, t1, K, hsub⟩ := B.kept
  have hl1 : LiveApart σ1 d.dmem := B.rt.2.1
  -- the blocks given back
  have hdsK : ∀ b ∈ ds, ∀ q, InRange b.1 b.2 q → ¬ KeptByte σ1 c.tb M1 t1 q := fun b hb ↦
    K.state.off_block hl1 (hds b hb).1 fun ⟨p, hp, hx⟩ ↦ (hds b hb).2.2.1 ⟨p, hsub p hp, hx⟩
  have hdsF : ∀ q, InBlocks ds q → Free c q := fun q ⟨b, hb, hq⟩ ↦ (hds b hb).2.2.2 q hq
  have old : ∀ b ∈ σ2.live, b ∈ σ1.live := fun b hb ↦ (mem_eraseAll_nodup (live_distinct hl1) (hlive ▸ hb)).1
  -- the objects are none of the process's
  have hobj : ∀ q, Out c q → ¬ (KeptByte σ1 c.tb M1 t1 q ∨ InRegions execOnly.readOnly q) := fun q hq ↦ by
    have hq := out_obj hq
    rintro (h | ⟨r, hr, hx⟩)
    · rcases K.grow q h with h | h
      · exact hc.apart q (obj_call hq) h
      · exact free_steady h (obj_steady hc hq)
    · exact ((hc.execOnly.held r hr).2 q hx).2.2 (obj_call hq)
  have ro : ∀ q, InRegions execOnly.readOnly q → (d.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ ¬ InBlocks ds q := fun q hq ↦ by
    have h := fun h ↦ K.state.objects.2 q h hq
    exact ⟨Option.isSome_iff_ne_none.2 fun h' ↦ h (.inr (.inl (Option.isNone_iff_eq_none.2 h'))), fun h' ↦ h (.inl h'), fun ⟨b, hb, h'⟩ ↦ h (.inr (.inr ⟨b, (hds b hb).1, h'⟩))⟩
  have kq : ∀ q, KeptByte σ1 c.tb M1 t1 q ∨ InRegions execOnly.readOnly q → (d.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ ¬ InBlocks ds q := fun q hq ↦ by
    rcases hq with h | h
    · obtain ⟨h1, h2⟩ := keptByte_at K.state hl1 h
      exact ⟨h1, h2, fun ⟨b, hb, h'⟩ ↦ hdsK b hb q h' h⟩
    · exact ro q h
  have quiet : Quiet σ1 σ2 d.dmem out.dmem fun q ↦ KeptByte σ1 c.tb M1 t1 q ∨ InRegions execOnly.readOnly q := {
    threads := F.2.2.2.2.2.2
    live := F.2.2.1
    same := fun q hq ↦ let ⟨h1, h2, h3⟩ := kq q hq; F.get_eq h2 (fun h ↦ hobj q h hq) h3 h1
    own := fun q hq h ↦ by
      obtain ⟨h1, h2, h3⟩ := kq q hq
      rcases F.2.2.2.2.1 q h with h | h | h
      · exact h2 h
      · exact isNone_not_some h h1
      · exact h3 h
    keep := fun b hb ⟨p, hp, hx⟩ ↦ by
      rw [hlive]
      exact mem_eraseAll hb fun h ↦ (kq p hp).2.2 ⟨b, h, hx⟩
    new := fun b hb ↦ .inl (old b hb) }
  obtain ⟨t', hS, hsub2⟩ := K.state.keep (rt := c.rt) hl1 B.rt.2.2 ⟨quiet, fun q hq ↦ hh q hq (K.state.hole q hq), F.2.1, F.2.2.1, F.2.2.2.2.2.1⟩
  -- a steady byte
  have st : ∀ q, Steady c q → (out.dmem.get? q).isSome ∧ (¬ Out c q → out.dmem.get? q = d.dmem.get? q) := fun q hq ↦ by
    obtain ⟨h1, h2, -⟩ := B.steady hq
    have h3 : ¬ InBlocks ds q := fun h ↦ free_steady (hdsF q h) hq
    exact ⟨F.kept_at h1 h2 h3, fun h ↦ F.get_eq h2 h h3 h1⟩
  have stk : ∀ q, scratch m2 c.S q ∨ InRange (reg m2 .rdi) 296 q → InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q := fun q hq ↦ by
    have h0 := rsp_facts hc
    have hb := base_toNat hc
    have hr : (rspOf m2).toNat = (rspOf c.m).toNat - 976 := by rw [A.frame.rsp]; exact KeccakGkr.toNat_sub_of_le (S := 976) (by omega)
    have hS : c.S = c.n - 976 := rfl
    rw [KeccakGkr.inRange_num (KeccakGkr.toNat_sub_of_le (S := c.n) (by omega)) (by omega)]
    rcases hq with hq | hq
    · rw [KeccakGkr.scratch_iff (by omega)] at hq
      omega
    · rw [A.result, KeccakGkr.inRange_num (frm_toNat hc (o := 64) (by omega) (.inl (by omega))) (by omega)] at hq
      omega
  refine ⟨hdf, hsaved, fun q hq ↦ ?_, fun q h1 h2 _ h4 ↦ (st q ⟨h1, h2, h4⟩).1, σ2, M1, t', ⟨F.2.1, F.2.2.1, F.2.2.2.2.2.1⟩, hS, fun q h ↦ ?_, fun b hb hm ↦ ?_, fun b hb ↦ K.fresh b (old b hb), fun q h ↦ K.grow q (hsub2 q h)⟩
  · have hs : Steady c q := ⟨Option.isSome_iff_ne_none.2 fun h ↦ hq (.inr (.inr (.inr (.inr (Option.isNone_iff_eq_none.2 h))))), fun h ↦ hq (.inr (.inr (.inl h))), fun h ↦ hq (.inr (.inr (.inr (.inl (.inr h)))))⟩
    have hk : ¬ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q := fun h ↦ hq (.inr (.inl h))
    have ho : ¬ Out c q := fun h ↦ h.elim (fun h ↦ hq (.inl h)) hk
    exact ((st q hs).2 ho).trans (((B.steady hs).2.2 (fun h ↦ hk (stk q (.inl h))) fun h ↦ hk (stk q (.inr h))).trans (A.same q hq))
  · rcases F.2.2.2.2.1 q h with h | h | h
    · exact K.own q h
    · by_contra hn
      refine isNone_not_some h (B.steady (q := q) ⟨Option.isSome_iff_ne_none.2 fun h ↦ hn (.inr (.inl (Option.isNone_iff_eq_none.2 h))), fun h ↦ hn (.inl h), ?_⟩).1
      have img : ∀ {p}, StatByte c.tb p → (d.dmem.get? p).isSome := fun hp ↦ (state_img K.state (stat_img hp)).1
      rintro (h' | ⟨b, hb, ⟨p, hp, hx⟩, hin⟩)
      · rcases h' with (h' | h') | h'
        · exact hn (.inr (.inr (.inl (.inl h'))))
        · exact isNone_not_some h (img h')
        · exact hn (.inr (.inr (.inl (.inr h'))))
      · rcases hp with (hp | hp) | hp
        · exact hn (.inr (.inr (.inr ⟨b, hb, ⟨p, .inl hp, hx⟩, hin⟩)))
        · exact (state_img hc.kept (stat_img hp)).2.2 b hb hx
        · exact hn (.inr (.inr (.inr ⟨b, hb, ⟨p, .inr hp, hx⟩, hin⟩)))
    · exact hdsF q h
  · obtain ⟨h1, h2⟩ := K.blocks b hb hm
    refine ⟨?_, fun q hq h ↦ h2 q hq (hsub2 q h)⟩
    rw [hlive]
    exact mem_eraseAll h1 fun h ↦ hm ((hds b h).2.1 hb)

end

end ProverX64V3Clmul.Shim.ExecuteExit
