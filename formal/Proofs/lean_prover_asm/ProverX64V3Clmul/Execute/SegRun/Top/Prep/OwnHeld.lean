module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Launch

/-!
# `segments::run`'s dispatch (x86-64): the function's blocks by name at `Launch`

`launch_ownHeld`: at `Launch` the function's own blocks are the named ones (`OwnHeld`, no output's
yet): `Ready`'s (`Ready.blocks`: the prediction's three `Vec`s, the bounds', `frame1`'s buffer) and
the ones part (b) took (`launchOwn`: the outputs' block, the pages' copy, the g-power table's). Their
headers and pointers lie in frame words that part (b) keeps (`Go.frame`) or wrote (`LaunchFacts`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)

public section

/-- The pages' copy is the block of a `Vec` of `n` pointers, full. -/
theorem pagesBlk_eq {n : Nat} (hn : n < 2 ^ 64) (a : BitVec 64) :
    (⟨BitVec.ofNat 64 n, a⟩ : VecHdr).block 8 = pagesBlk n a := by
  have e : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold VecHdr.block pagesBlk
  by_cases h : n = 0
  · subst h
    rfl
  · have h' : BitVec.ofNat 64 n ≠ 0 := fun h0 ↦ h (by rw [← e, h0]; rfl)
    simp only [h, h', ite_false, e]

variable [Host] {c : Ctx}

/-- **The function's blocks by name at `Launch`.** -/
theorem launch_ownHeld (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own bl' own' : List Region} {σ σ' : RtState}
    {tb : Option GPowHdr} {st0 st : MachineState} (hR : Ready c s t yp p n es' bl own σ tb st0)
    {it bp ob pp : BitVec 64} {hm : MemHdrs} {pg : Nat → BitVec 64}
    (hr : FxOk c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
      (c.es0 ++ es') bl)
    (hLa : Launch c s t yp p n es' bl' own' σ' tb st)
    (hF : LaunchFacts c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
      (c.es0 ++ es') ob pg bl' own' σ' st.data)
    (hpp : WordAt st.data.dmem (c.R + 784#64) 8 pp.toNat)
    (ho : own' = launchOwn hm yp n c.threads ob pp own) :
    ∃ h buf, OwnHeld c yp own' (fun _ ↦ False) h buf st.data.dmem ∧ h.ob = ob ∧
      h.cap = segmentCount n c.threads := by
  have hgo : Go c σ st0.data.dmem σ' st.data.dmem := hF.go
  obtain ⟨hc, hd, ha, bp', fb, hP, hA, h112, hperm, f, hf, hf0, hf1⟩ := hR.blocks
  -- a `Vec`'s header in the frame's kept words
  have vec : ∀ {o len : Nat} {v : VecHdr}, o + 24 ≤ 448 →
      VecHdrAt st0.data.dmem (c.R + BitVec.ofNat 64 o) v len →
      VecHdrAt st.data.dmem (c.R + BitVec.ofNat 64 o) v len := fun ho hv ↦
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hv fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hgo.frame _ (by unfold KeepO; omega)
  have hpages : yp.1.pages < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
      (Nat.lt_trans hr.pagesLt (by norm_num))
  have hcap : (BitVec.ofNat 64 yp.1.pages).toNat = yp.1.pages := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpages]
  obtain ⟨pp', h776, h784, h792, -, -⟩ := hF.copy
  have epp : pp' = pp := BitVec.eq_of_toNat_eq (h784.2.symm.trans hpp.2)
  -- the blocks, up to order
  have hall : own'.Perm (Hdrs.all ⟨hm.gh, ⟨BitVec.ofNat 64 yp.1.pages, pp⟩, hc, hd, ha, ob,
      segmentCount n c.threads, bp', segmentCount n c.threads + 1⟩ yp.1.g fb) := by
    rw [ho, List.perm_iff_count]
    intro b
    have h := hperm.count_eq b
    unfold launchOwn Hdrs.all Hdrs.vecs
    rw [pagesBlk_eq hpages]
    simp only [List.count_append] at h ⊢
    rw [h, show ProverX64V3Clmul.Execute.SegRun.outBytes = 584 from rfl]
    omega
  have hnd : own'.Nodup := by
    refine (List.pairwise_append.mp hLa.ownApart.2).2.1.imp_of_mem fun {a b} hx _ hap e ↦ ?_
    have := (hLa.ownLive a hx).2
    subst e
    unfold Apart at hap
    omega
  refine ⟨_, fb, {
    table := hF.table
    pages := ⟨yp.1.pages, ⟨by rw [hcap]; exact h776, ?_, ?_, Nat.le_of_eq hcap.symm⟩⟩
    cursors := ⟨_, vec (o := 328) (by decide) hP.cursors⟩
    steps := ⟨_, vec (o := 360) (by decide) (by
      have h := hP.dcurs
      rwa [show c.R + 328#64 + 32#64 = c.R + BitVec.ofNat 64 360 by
        rw [BitVec.add_assoc]; rfl] at h)⟩
    args := ⟨_, vec (o := 384) (by decide) hA.hdr⟩
    bounds := hgo.word (o := 112) h112 fun i hi ↦ by unfold KeepO; omega
    flag := ⟨f, hgo.word (o := 7) hf fun i hi ↦ by unfold KeepO; omega, ?_⟩
    len := ?_
    mem := fun b ↦ hall.mem_iff.trans (or_iff_left id).symm
    nodup := hall.nodup_iff.mp hnd
    off := fun _ h ↦ h.elim }, rfl, rfl⟩
  · rw [show c.R + 776#64 + 8#64 = c.R + 784#64 by rw [BitVec.add_assoc]; rfl]
    exact hpp
  · rw [show c.R + 776#64 + 16#64 = c.R + 792#64 by rw [BitVec.add_assoc]; rfl]
    exact h792
  · by_cases h0 : f = 0
    · obtain ⟨b, e, hw⟩ := hf0 h0
      exact .inr ⟨h0, b, e, hgo.word (o := 48) hw fun i hi ↦ by unfold KeepO; omega⟩
    · exact .inl ⟨h0, hf1 h0⟩
  · -- the counts' length, in the `Run`
    obtain ⟨k, hk, hle⟩ := hR.pre.countsLen
    refine ⟨k, hk.of_agree fun i hi ↦ ?_, hle⟩
    have hra : (c.ra, 288) ∈ objRegions c :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hma : (c.ma, 768) ∈ objRegions c := List.mem_cons_of_mem _ List.mem_cons_self
    have hin : InRange c.ra 288 (c.ra + BitVec.ofNat 64 40 + BitVec.ofNat 64 i) :=
      ProverX64V3Clmul.Hints.inRange_off (by omega)
    refine hgo.safe _ (hR.base.sofar.obj_safe hL hra hin) fun ht ↦ ?_
    exact not_inRange_both (hL.apart 3 4 (c.ma, 768) (c.ra, 288) (by decide) (by decide) rfl rfl)
      (hL.objs_noWrap _ hma) (hL.objs_noWrap _ hra)
      (ProverX64V3Clmul.Hints.inRange_sub (o := 48) (N := 648) (M := 768) (by decide) ht) hin

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
