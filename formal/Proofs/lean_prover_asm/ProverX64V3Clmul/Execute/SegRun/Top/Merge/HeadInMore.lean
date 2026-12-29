module

public import ProverX64V3Clmul.Execute.SegRun.Top.BridgeRest
public import ProverX64V3Clmul.Execute.SegRun.Top.HeldRest
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadInPart

/-!
# Part of `HeadIn` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadIn`:
`mergeWords`, `leaf`, `outs_agree`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut segmentCount bounds)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off)

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutAt OutHdrs mergedSeg mergeMems)

open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)

@[expose] public section

/-- The offsets and sizes of the frame's words `MergeAt` names, `HeadSlots`' aside: the outputs'
(`16`, `24`, `104`, `192`), the bounds' (`72`, `80`, `112`, `424`), the setup's, the prediction and
its arguments, its cursors' pointers, the g-power table. -/
def mergeWords : List (Nat × Nat) :=
  [(16, 8), (24, 8), (104, 8), (192, 8), (72, 8), (80, 8), (112, 8), (424, 8), (224, 8), (312, 8),
    (952, 8), (248, 8), (896, 4), (696, 4), (700, 4), (692, 4), (328, 96), (480, 8), (256, 8),
    (1744, 648)]

end

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d d' : DataMem}

/-- **The outputs' facts where memory agrees** on the outputs' block, each output's blocks and the
kit's data. -/
theorem Merged.outs_agree [ObPin] {yp : WalkState GPow} {p : Prediction Arg} {n k : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {s' : WalkState GPow}
    {gs : List SegOut} {w : WalkState GPow} {ob : BitVec 64} {obl : Nat → List Region}
    (hM : Merged c yp p n k es' bl own σ tb d s' gs w ob obl)
    (hag : ∀ i < gs.length, ∀ q, InRange ob (outBytes * gs.length) q ∨ InRegions (obl i) q ∨
      InRegions c.KS.ro q ∨ c.KS.reads q → d'.get? q = d.get? q) :
    ∀ i (g : SegOut), gs[i]? = some g →
      let g' : SegOut := if i < k then (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
        (Nat.beq (i + 1) gs.length), g.2.2) else g
      (∃ x : OutHdrs, OutAt d' (slot ob i) x g' ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
        x.seg.overCtrl.toNat % 16 = 0 ∧ (k ≤ i → x.seg.linkCtrl.toNat % 16 = 0)) ∧
      c.KS.Heap d' (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1 g'.2.2
        (obl i) ∧
      ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d' (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx ∧
        ∀ q, SegFixupsReads (slot ob i) fp ctrl g'.2.1.fixups.size tt.mask cp nch q →
          InRange (slot ob i) outBytes q ∨ InRegions (obl i) q := by
  intro i g hg
  have hi : i < gs.length := (List.getElem?_eq_some_iff.mp hg).1
  have ho := hM.outs i g hg
  dsimp only at ho ⊢
  obtain ⟨⟨x, hO, hx⟩, hH, fx, fp, ctrl, tt, cp, nch, addr, hF, hin⟩ := ho
  exact ⟨⟨x, outAt_keep hi hH hO (hag i hi), hx⟩, heap_keep hi hH (hag i hi), fx, fp, ctrl, tt, cp,
    nch, addr, fixups_keep hi hF hin fun q hq ↦ hag i hi q
      (hq.imp_right .inl), hin⟩

variable {s t yp : WalkState GPow} {p : Prediction Arg} {n k : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {st st' : MachineState}

/-- **`MergeAt` across a leaf on frame words it does not name.** -/
theorem MergeAt.leaf [ObPin] (hL : Layout c) {i j : Nat} (h : MergeAt c i s t yp p n k es' bl own σ tb st)
    {W : List (Nat × Nat)} (hW : Below W) (hsl : ∀ o ∈ slotOffs, OffW W o 8)
    (hmw : ∀ o ∈ mergeWords, OffW W o.1 o.2) (hhw : ∀ o ∈ heldW, OffW W o.1 o.2)
    (hat : c.At j st') (hdf : st'.data.df = false)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hs : SameOutside st.data.dmem st'.data.dmem (InWords c W)) :
    MergeAt c j s t yp p n k es' bl own σ tb st' := by
  have hso := h.base.sofar
  obtain ⟨hS, -⟩ := leafW hso hW hk hs
  have fa : ∀ {o m : Nat}, (o, m) ∈ mergeWords → o + m ≤ 2448 →
      AgreeAt st.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) m := fun ho hon ↦
    frameW_agree hso hW hs hon (hmw _ ho)
  have fw : ∀ {o m v : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) m v →
      (o, m) ∈ mergeWords → o + m ≤ 2448 → WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) m v :=
    fun hw ho hon ↦ WordAt.of_agree hw (fa ho hon)
  have bk : ∀ {o m v : Nat}, WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) m v →
      (o, m) ∈ mergeWords → o + m ≤ 2448 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) m v :=
    fun hw ho hon ↦ WordAt.of_agree hw fun i hi ↦ (fa ho hon i hi).symm
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ q, InRegions L q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun L hsub q ⟨r, hr, hin⟩ ↦
    hS.safe q (hso.live_safe (h.ownLive r (hsub hr)).1 hin)
  refine ⟨Base.leafW h.base hW hat hdf hk hs, h.pass, h.passE,
    h.site.write hL hso (fun _ hx ↦ .inl (inWords_scratch hso hW hx)) hs hk
      (frameW_agree hso hW hs (o := 64) (k := 8) (by decide) (hsl 64 (by decide))),
    h.slots.imp fun _ hsS ↦ slots_leafW hso hW hs hsl hsS,
    ⟨h.env.1.step hL hso hS, h.env.2.step hS⟩, h.fit, ?_, ?_, ?_, ?_, h.ownLive, h.disj,
    ⟨h.objs.1, fun i hi ↦ hk _ (h.objs.2.1 i hi), fun i hi ↦ hk _ (h.objs.2.2.1 i hi),
      fun i hi ↦ hk _ (h.objs.2.2.2 i hi)⟩⟩
  · obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, hpo⟩ := h.pred
    have h96 : AgreeAt st.data.dmem st'.data.dmem (c.R + 328#64) 96 :=
      fa (o := 328) (m := 96) (by decide) (by decide)
    refine ⟨hc, hd, ha, hP.agree h96 (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_),
      hA.agree (fun i hi ↦ ?_) (fun i hi j hj ↦ ?_), hcs, hds, has, fw h480 (by decide) (by decide),
      fw h256 (by decide) (by decide), fun ob L h24 h16 ↦ hpo ob L (bk h24 (by decide) (by decide))
        (bk h16 (by decide) (by decide))⟩
    · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hj)
    · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hj)
    · have e : c.R + 384#64 + BitVec.ofNat 64 i = c.R + 328#64 + BitVec.ofNat 64 (56 + i) := by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact congrArg (fun x ↦ c.R + BitVec.ofNat 64 x) (by omega)
      rw [e]
      exact h96 _ (by omega)
    · exact inOwn _ has _ (vec_elem_in hA.hdr hi hj)
  · obtain ⟨hnn, h224, h312, h952, h248, h896, h696, h700, h692⟩ := h.setup
    exact ⟨hnn, fw h224 (by decide) (by decide), fw h312 (by decide) (by decide),
      fw h952 (by decide) (by decide), fw h248 (by decide) (by decide),
      fw h896 (by decide) (by decide), fw h696 (by decide) (by decide),
      fw h700 (by decide) (by decide), fw h692 (by decide) (by decide)⟩
  · obtain ⟨bp, h112, h80, hbs, hbo, h424, h72⟩ := h.bounds
    have hbS : ∀ q, InRange bp (8 * (segmentCount n c.threads + 1)) q →
        st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      hS.safe q (hso.live_safe (h.ownLive _ hbo).1 hq)
    exact ⟨bp, fw h112 (by decide) (by decide), fw h80 (by decide) (by decide),
      fun i hi ↦ WordAt.of_agree (hbs i hi) fun j hj ↦ hbS _ (inRange_off (by omega)),
      hbo, fw h424 (by decide) (by decide), fw h72 (by decide) (by decide)⟩
  · obtain ⟨s', gs, w, ob, obl, hM⟩ := h.model
    refine ⟨s', gs, w, ob, obl, hM.run, hM.len, hM.le, hM.merged, hM.fits,
      hM.objs.step hL hso h.env.1 (fun r hr ↦ hso.live_of_lv (List.mem_append_left _ hr)) hS,
      hM.outs_agree fun i hi q hq ↦ ?_,
      OutsPin.agree hM.held (fa (by decide) (by decide)) (fa (by decide) (by decide))
        (fun r hr ↦ frameW_agree hso hW hs (heldW_le r hr) (hhw r hr))
        (fun i hi ↦ hS.safe _ (hso.obj_safe hL (r := (c.ra, runBytes))
          (by simp [objRegions]) (countsLen_in hi))) inOwn
        (linksKept_of fun i hi ↦ hS.safe _ (hso.obj_safe hL (r := (c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi))), hM.own,
      fw hM.base (by decide) (by decide), fw hM.stop (by decide) (by decide),
      fw hM.num (by decide) (by decide)⟩
    rcases hq with hq | hq | hq | hq
    · exact hS.safe q (hso.live_safe (h.ownLive _ hM.own).1 hq)
    · exact inOwn _ (hM.held.sub i hi) q hq
    · exact hS.safe q (h.env.1.kit_safe (.inl hq))
    · exact hS.safe q (h.env.1.kit_safe (.inr hq))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
