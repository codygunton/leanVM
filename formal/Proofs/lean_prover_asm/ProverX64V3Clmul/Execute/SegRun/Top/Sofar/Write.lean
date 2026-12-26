module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Next

/-!
# `segments::run`'s cuts (x86-64): `Sofar` across the call's own writes

`Sofar.write`: memory that changed only at bytes the call writes itself (`Wable`: its stack, the
objects, its live blocks) and kept its mapped bytes keeps `Sofar`, the runtime unchanged. Every
part's walks between calls use it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Runtime (LiveApart.of_kept GotSlots.of_sameOutside RtPre.of_same)

public section

variable [Kraken.Labels] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
  {d d' : DataMem}

/-- The entry's machine with memory `d` has the entry's RSP. -/
theorem Ctx.rsp_virt (c : Ctx) (d : DataMem) : rspOf (c.virt d) = rspOf c.m0 := rfl

/-- **`Sofar` across the call's own writes**: memory `d'` agrees with `d` but at bytes `W` the call
writes itself (`Wable`) and keeps `d`'s mapped bytes. -/
theorem Sofar.write (h : Sofar c σ lv tb d) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d') :
    Sofar c σ lv tb d' := by
  have hw : ∀ p, W p → ¬ σ.own p ∧ ¬ TableMem tb p ∧ ¬ c.E.reads σ (c.virt d) p ∧ OffGot p ∧
      (d.get? p).isSome := fun p hp ↦ h.wOk p (hW p hp)
  have hrd : ∀ q, c.E.reads σ (c.virt d) q → d'.get? q = d.get? q :=
    fun q hq ↦ hso q fun hp ↦ (hw q hp).2.2.1 hq
  have hrf := h.reads_iff ⟨rfl, rfl⟩ hrd
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi hp ↦ (hw _ hp).2.2.2.1 l hl i hi rfl
  have hhole : HoleKept (c.virt d) (c.virt d') :=
    HoleKept.of_sameOutside (m := c.virt d) (m' := c.virt d') hso fun p hp ↦ (hw p hp).2.2.2.2
  refine ⟨c.rt.inv_frame σ _ _ h.inv fun p hp ↦ hso p fun hW' ↦ (hw p hW').1 hp,
    LiveApart.of_kept h.apart hk, fun p hp ↦ ?_, fun p hp ↦ hk p (h.kept p hp),
    GotSlots.of_sameOutside h.got hso hgot, ?_, fun b hb ↦ ?_, fun t ht ↦ ?_,
    h.tabStep, h.hole.trans hhole, h.stackLive,
    RtPre.of_same (m := c.virt d) (m' := c.virt d') h.rtPre rfl hk hso (fun p hp ↦ (hw p hp).1)
      hgot, h.fresh, h.objsOff, h.objsLive, fun q hq ↦ ?_, fun p hp ↦ ?_,
    fun q hq ↦ h.tabReads q ((hrf q).mp hq),
    fun b hb ↦ h.tabLine b ((h.line_iff ⟨rfl, rfl⟩ hrd b).mp hb), h.tabSrc,
    h.image_agree fun q hq ↦ hso q fun hp ↦ (h.ro_quiet hq).2.2.2 (hW q hp), h.roReads⟩
  · by_cases hp' : W p
    · exact absurd (h.wable_same (hW p hp')) hp
    · rw [hso p hp']
      exact h.same p hp
  · refine h.next_keep ⟨rfl, rfl⟩ (LiveApart.of_kept h.apart hk) hrd (fun _ ho ↦ .inl ho) (fun b ↦ ?_)
      fun _ hb ↦ .inl hb
    by_cases hb : b ∈ lv ++ tableNew c.tb0 tb
    · exact ⟨fun _ ↦ .inr hb, fun _ ↦ h.live_of_new hb⟩
    · exact ⟨fun hl ↦ .inl ⟨hl, hb⟩, fun hx ↦ hx.elim And.left fun hx ↦ absurd hx hb⟩
  · rcases h.handed b hb with hb' | hb'
    · exact .inl hb'
    · exact .inr ⟨fun i hi ↦ hk _ (hb'.1 i hi), hb'.2⟩
  · obtain ⟨h1, h2, h3⟩ := h.table t ht
    exact ⟨DlogTableAt.of_agree h1 hk fun p hp ↦ hso p fun hW' ↦ (hw p hW').2.1 hp, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := h.reads q ((hrf q).mp hq)
    exact ⟨h1, h2, hk _ h3⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.wOk p hp
    exact ⟨h1, h2, fun hq ↦ h3 ((hrf p).mp hq), h4, hk _ h5⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
