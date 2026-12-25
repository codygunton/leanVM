module

public import ProverX64V3Clmul.Ntt.Transform.ValHoOwnPart
public import ProverX64V3Clmul.Ntt.Transform.ValHoHead

/-!
# `drain`'s entry for the hand-over's trampoline's own code

The own code's lemmas (`ValHoOwnPart`) read the facts at `drain`'s entry `Call.HoDrainAt`, `Call.HoRsOff` and the
job's bytes off the runtime's state. This module gives them at the dispatch site: `Call.hoDrainAt_entry`, from the fact at
the hand-over's head (`c1231`), the head's facts (`Call.HoHead`) and the kit's `AtDrain`. The counter is off `drain`'s
scratch stack there (`HoDrainAt.ctr`): the kit's `HeadInv.stackX` puts the call's stack off the pool's memory.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime.StepsKit (Ctr)

@[expose] public section

section
variable [Host] {c : Call}

/-- **The kit's facts at the hand-over's head for the worker of `drain`'s entry**: the head's facts (`HeadInv`) at
the `WORKER_ID` that the kit's `AtDrain` names, whose word the publication does not write. -/
theorem Call.headInv_drain (h : Pre c) (hS : fsz + 8 ≤ c.S) {k Sd w0 : Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} {st' : MachineState} (hdn : c.DoneAt [] σc lines d)
    (hit : WordAt d.dmem c.itA 1 0) (hro : c.RoAt d.dmem)
    (hA' : AtDrain hoK k (c.kctx w0) c.hoN Sd d st') : HeadInv hoK (c.kctx w0) σc lines d := by
  obtain ⟨w1, hw1, hlt1⟩ := hdn.choose_spec.1.2.2.1.2.2.1
  have hI : HeadInv hoK (c.kctx w1) σc lines d := h.headInv hS rfl hoK_vt hdn hit hro hw1 hlt1
  have hw0 : WordAt d.dmem c.cell 8 w0 := hA'.pre.2.2.2.2.2.2.1.of_agree fun i hi ↦ by
    have hin : InRange c.cell 8 (c.cell + BitVec.ofNat 64 i) :=
      ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
    have hsh : (c.kctx w1).X.Shared lines d.dmem (c.cell + BitVec.ofNat 64 i) := .inr (.inr (.inr hin))
    refine (hA'.keep.same _ ?_).symm
    rintro (hx | hx | ⟨hT, hx⟩ | hx)
    · exact hI.pub.itCell (hx ▸ hin)
    · exact hI.stackX _ (hI.fr.frame_stk hx) hsh
    · exact (hI.pool hT).cellApart i hi hx
    · exact hI.stackX _ (hI.fr.out_stack hx).1 hsh
  exact h.headInv hS rfl hoK_vt hdn hit hro hw0 hA'.pre.2.2.2.2.2.2.2.1

/-- **The facts at `drain`'s entry the own code reads** (`Call.HoDrainAt`, `Call.HoRsOff` and the job's bytes off
the runtime's state and mapped), at the hand-over's dispatch site, from the fact at its head, the head's facts
(`Call.HoHead`), the kit's `AtDrain` and `Fresh` off `transform`'s stack (`Call.FreshOff`). -/
theorem Call.hoDrainAt_entry {k Sd w0 : Nat} (h : Pre c) (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hs4 : c.SlotR4)
    (hF : c.FreshOff) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st) (hH : c.HoHead Sd st.data)
    (hA' : AtDrain hoK k (c.kctx w0) c.hoN Sd st.data st') :
    c.HoDrainAt Sd (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data ∧
      c.HoRsOff Sd (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data ∧
      ∀ q, c.J q → OffRt (c.hoRt st.data).1 c.T c.sc.tbs c.sc.off (c.hoRt st.data).2 q ∧
        (st'.data.dmem.get? q).isSome := by
  obtain ⟨⟨-, hb⟩, -, -, -, hmem⟩ := hA.p
  have hnf : c.plan.fusesRows = false := (hb.seg.2.2.2.1 rfl : c.HoAt g).2.2.2.2.2.2.2.1
  rw [c.memAt_eq (i := 1231) (by decide)] at hmem
  obtain ⟨pool, f, z, -, σ', l', hdn', hJH', hit, -, hro⟩ := hmem.2 hnf
  obtain ⟨hdn, hJH⟩ := Call.hoRt_spec ⟨σ', l', hdn', hJH'⟩
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  have hSd' : Sd + drainFrame + 8 ≤ (c.kctx w0).S := by show _ ≤ c.S - fsz; omega
  have hI := c.headInv_drain h hS hdn hit hro hA'
  have hcell := h.cell_off hS (K := hoK) rfl hdn w0
  have hk := hA'.keep
  have hk0 : Kept c.m0.dmem st'.data.dmem := fun q hq ↦ hk.kept q (hdn.choose_spec.2.2.2 q hq)
  have stk : ∀ q, scratch st'.data (Sd + drainFrame) q → hoK.Stk (c.kctx w0) q := fun q hq ↦
    scratchRet_stk hI.fr hA'.rsp hSd' (scratch_ret hq)
  have cnt : ∀ q, Ctr st'.data q → (c.kctx w0).X.Shared (c.hoRt st.data).2 st.data.dmem q := fun q hq ↦
    .inl (.inl ⟨hA'.T2, .inl (cnt_pool (p := c.pool) (by
      rw [← show reg st'.data .rdi = c.pool from hA'.rdi]; exact hq))⟩)
  have hbf := c.hoBf_kit h hS hdn hJH hH.heapOff w0
  have hag : ∀ q, (¬ hoK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared (c.hoRt st.data).2 st.data.dmem q) ∨
      (InRange (c.kctx w0).base hoK.fsz q ∧ ¬ DispW hoK (c.kctx w0) st.data q) →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hq.elim (fun h1 ↦ hk.keepOff hI h1.1 h1.2) fun h1 ↦ hk.frame q h1.2 h1.1
  obtain ⟨hpre, -, -, hjh, -⟩ := hH.pub w0 _ hag hk.kept
  obtain ⟨hrt, htls⟩ := rt_tls_of_pubKeep hI hk hcell
  have hHd : c.H st.data.dmem = c.H st'.data.dmem := h.heapReads _ _ fun p hp ↦
    (hag p (.inl (hbf p (hp.elim .inl fun h1 ↦ .inr (.inl h1))))).symm
  have hFr : ∀ p, RtMem c.σ c.T c.sc.lines c.m0.dmem p → c.j.Fresh p := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFr, -⟩ := h.pre
    exact hFr
  have hJm : ∀ p, c.J p → (c.m0.dmem.get? p).isSome := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJm, -⟩ := h.pre
    exact hJm
  have hjb := c.ho_jobBytes h hS hs4 hdn hI
  have hoff := c.ho_offRt h hs4 hdn
  refine ⟨⟨hrt, htls, hjh, fun q hq ↦ hFr q (hdn.rtMem ?_), fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hs hc ↦ hI.stackX q (stk q hs) (cnt q hc), fun q hq ↦ ?_, hpre⟩,
    fun q hq ↦ ⟨hoff q (.inl hq), ?_, ?_, ?_, ?_⟩,
    fun q hJ ↦ ⟨hoff q (.inr hJ), hk0 q (hJm q hJ)⟩⟩
  · -- the memory the runtime could hand out at `drain`'s entry, at the head
    rcases hq with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (isNone_of_kept hk.kept h1))
    · exact .inr (.inr h1)
  · -- the job's bytes: off the call's stack and the shared bytes
    have h1 := hbf q (hq.elim .inl fun ⟨b, hb, hin⟩ ↦ .inr (.inl ⟨b, hHd ▸ hb, hin⟩))
    exact fun h2 ↦ h2.elim (fun h2 ↦ h1.1 (stk q h2)) fun h2 ↦ h1.2 (cnt q h2)
  · -- the scratch stack is the call's stack, the counter a shared byte
    rcases hq with hq | hq
    · exact ⟨offRt_of_stk hI hcell (stk q hq), hk.kept q (hI.stkMapped q (stk q hq))⟩
    · have hsh := cnt q hq
      exact ⟨⟨(hI.own q hsh).1, hI.got hsh, fun i hi hs ↦ hs.elim (fun h1 ↦ (hcell i hi q h1).2 hsh)
        fun h1 ↦ hI.linesApart i hi q h1 (.inl ⟨hA'.T2, .inl (cnt_pool (p := c.pool) (by
          rw [← show reg st'.data .rdi = c.pool from hA'.rdi]; exact hq))⟩)⟩, hk.kept q (hI.mapped q hsh)⟩
  · -- the scratch stack is `transform`'s own stack, mapped at its entry and off `Fresh`
    have hq' := (Pre.kstk_iff hS rfl w0).mp (stk q hq)
    exact hF q (h.entry_frame_mapped hq') (.inl hq')
  · -- the regions mapped: `transform`'s frame, the sink's `call` slot, the window's words
    have frm : ∀ {o n : Nat}, o + n ≤ 624 → InRange (c.tpB + BitVec.ofNat 64 o) n q →
        (st'.data.dmem.get? q).isSome := fun hon hq' ↦ by
      obtain ⟨o', -, h2, rfl⟩ := h.frameByte (by omega) hq'
      refine hk.kept _ (hI.stkMapped _ ?_)
      rw [show c.tpB + BitVec.ofNat 64 o' = (c.kctx w0).base + BitVec.ofNat 64 (o' + 8) from
        (kbase_off (fun _ ↦ c.tpB) o').symm]
      exact hI.fr.frame_stack (show o' + 8 < 640 by omega)
    obtain ⟨r, hr, hin⟩ := hq
    simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frm (o := 176) (n := 8) (by decide) hin
    · exact frm (o := 88) (n := 16) (by decide) hin
    · exact frm (o := 296) (n := 8) (by decide) hin
    · exact frm (o := 216) (n := 24) (by decide) hin
    · exact frm (o := 328) (n := 32) (by decide) hin
    · exact frm (o := 128) (n := 8) (by decide) hin
    · exact frm (o := 152) (n := 1) (by decide) hin
    · exact hk0 _ (h.entry_slot_mapped hin)
    · exact hk0 _ (h.entry_win_mapped hin)
  · -- off `drain`'s scratch stack
    intro hs
    rcases (hjb q (.inl hq)).2 with h1 | ⟨o, h16, ho, rfl⟩
    · exact h1.1 (stk q hs)
    · exact scratchRet_frame hI.fr hA'.rsp hSd' h16 ho (scratch_ret hs)
  · exact fun hc ↦ (hjb q (.inl hq)).1 (cnt q hc)
  · exact fun ⟨i, hi, hc⟩ ↦ (hoff q (.inl hq)).2.2 i hi (.inl hc)

end

#guard_axioms Call.hoDrainAt_entry

end

end ProverX64V3Clmul.Ntt.Transform
