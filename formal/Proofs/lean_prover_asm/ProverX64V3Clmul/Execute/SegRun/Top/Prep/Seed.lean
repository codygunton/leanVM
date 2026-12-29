module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerData
import ProverAsm.Heavy

/-!
# The launch's facts from the cut at 2006 alone (x86-64)

`LIn.of_seed`: `LIn` from what the preparation leaves at 2006: the merge's facts (`MergeKeep`), the objects, the function's blocks by name (`OwnHeld`), the captures of the
closure, the pages' copy. No fact of the preparation's own run is used, so any proof of the cut can supply it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun (WorkerEnvAt ParLoAt outBytes)
open ProverX64V3Clmul.Execute.WalkMem (pageBytes)
open ProverX64V3Clmul.Pool.FinishCall (live_mapped)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {st : MachineState}

/-- **The launch's facts from the cut at 2006** (see the module's docstring). -/
theorem LIn.of_seed (hL : Layout c) (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hb : Base c 2006 σ (bl ++ own) tb st)
    (hp : ∃ v, Pass c s t p n v ∧ yp = (ProverAsm.Model.Segments.execDriver c.plan).prepare v (ProverAsm.Model.Segments.reach p n)) (hE : PassE c p n yp es')
    (hK : MergeKeep c yp p n ob bl own σ tb st.data.dmem) (hO : ObjsHeld c σ tb st.data.dmem yp (c.es0 ++ es') bl)
    (hs : ∃ it, HeadSlots c it st.data.dmem)
    (hbp : ∃ bp : BitVec 64, WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧ WorkerEnvAt st.data.dmem (launchEnv c ob bp) (Pass.bs n c.threads).length)
    (hpl : ParLoAt st.data.dmem (c.R + 768#64) (ProverAsm.Model.Segments.parLo p (Pass.bs n c.threads)))
    (hh : ∃ (h : Hdrs) (buf : List Region), h.ob = ob ∧ h.cap = segmentCount n c.threads ∧ OwnHeld c yp own (fun _ ↦ False) h buf st.data.dmem)
    (hpg : ∃ (h cp : VecHdr) (pg : Nat → BitVec 64), ∃ ctrl ht, SegRun.MemAt st.data.dmem c.ma h pg ctrl ht yp.1 ∧ VecHdrAt st.data.dmem (c.R + 776#64) cp yp.1.pages ∧
      (∀ b ∈ cp.block 8, b ∈ own ∧ b ≠ outBlock c n ob) ∧
      ∀ i < yp.1.pages, WordAt st.data.dmem (cp.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat ∧ (pg i, pageBytes) ∈ bl) :
    ∃ pg r, LIn c s t yp p n es' bl own σ tb ob pg r st := by
  obtain ⟨bp, h112, henv⟩ := hbp
  obtain ⟨h, buf, e1, e2, hH⟩ := hh
  obtain ⟨ph, cp, pg, ctrl, ht, hM, hcp, hcb, hw⟩ := hpg
  have so := hb.sofar
  have hpw := hK.disj.2
  rw [bs_len] at henv
  have own' : ∀ {b}, b ∈ own → b ∈ bl ++ own := fun hb ↦ List.mem_append_right _ hb
  have hrd : ∀ {b}, b ∈ bl ++ own → ∀ q, InRange b.1 b.2 q → ¬ c.K.reads q := fun hb q hin hq ↦ so.off_block (.inr (.inl hq)) hb hin
  refine ⟨pg, ⟨σ, st.data.dmem, bl ++ own, tb, 0, bp, 0, yp.1.pages, segmentCount n c.threads,
    own32 p ((Pass.bs n c.threads).getD 0 0) ((Pass.bs n c.threads).getD (segmentCount n c.threads) 0), h.hg, yp.1.g⟩, hL, .of_pre h0,
    ⟨hb, hp, hE, hs, hK.segs, hK.env, ?_⟩, ⟨hE.1.inv, hH.table, fun b hb ↦ hH.table_sub hb, ?_, ?_, henv, ?_, ?_, ?_, hH.len, hE.1.streams⟩,
    ⟨hK, hO, ?_, h, buf, hH, e1, e2⟩, rfl, rfl, rfl, rfl⟩
  · obtain ⟨bp', h1, -, h3, h4, -⟩ := hK.bounds
    obtain rfl : bp' = bp := BitVec.eq_of_toNat_eq (h1.2.symm.trans h112.2)
    exact ⟨ob, bp', henv, hK.out, h4, h3⟩
  · -- the table's blocks: each once among the function's
    exact List.Pairwise.imp_of_mem (fun h1 h2 hne ↦ apart_of_ne hpw (own' (hH.table_sub h1)) (own' (hH.table_sub h2)) hne)
      (List.nodup_append'.1 (List.nodup_append'.1 hH.nodup).2.1).1
  · obtain ⟨v, hv, -⟩ := hp
    exact (ProverAsm.Model.Segments.prep_segs hv.prep).1
  · show ParLoAt _ _ (parLo32 _)
    rw [parLo32_fit hK.fit.1]
    exact hpl
  · refine ⟨cp, hcp, fun h0 ↦ ?_, fun i hi ↦ (hw i hi).1⟩
    have h0 : 0 < yp.1.pages := h0
    have hle := hcp.2.2.2
    have hm : (cp.ptr, 8 * cp.cap.toNat) ∈ cp.block 8 := by
      unfold VecHdr.block
      rw [ite_eq_right fun e ↦ by rw [e] at hle; simp at hle; omega]
      exact List.mem_singleton_self _
    obtain ⟨ho, hne⟩ := hcb _ hm
    refine ⟨ho, fun x hx ↦ ?_, hrd (own' ho), apart_of_ne hpw (own' hK.out) (own' ho) fun e ↦ hne e.symm⟩
    obtain ⟨_, hv⟩ := hH.pages
    obtain rfl := SegWalk.vecHdr_unique hv hcp
    have hvec : (h.hp.ptr, 8 * h.hp.cap.toNat) ∈ h.vecs := by
      unfold Hdrs.vecs
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr hm))))
    exact apart_of_ne hpw (own' ho) (own' (hH.table_sub hx)) fun e ↦ (List.nodup_append'.1 hH.nodup).2.2 hvec (List.mem_append_left _ (e ▸ hx))
  · exact fun i hi ↦ ⟨(hw i hi).2, hrd (List.mem_append_left _ (hw i hi).2)⟩
  · intro pt hpt i hi
    obtain rfl : pt = ph.ptr := BitVec.eq_of_toNat_eq (hpt.2.symm.trans hM.pages.hdr.2.2)
    exact hM.pages.ptr i hi

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.LIn.of_seed
