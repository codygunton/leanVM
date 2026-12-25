module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Hints.Words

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

omit [Kraken.Labels] in
/-- A byte of a region is its base plus its offset. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    (p - a).toNat < n ∧ a + BitVec.ofNat 64 (p - a).toNat = p :=
  ⟨h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

omit [Kraken.Labels] in
/-- A block of the `TABLE` built from `tb0` to `tb` is one of `tb`'s blocks. -/
theorem mem_tableNew {tb0 tb : Option GPowHdr} {x : Region} (h : x ∈ tableNew tb0 tb) :
    ∃ hg, tb = some hg ∧ x ∈ hg.blocks ProverAsm.Model.Hints.babyTable := by
  rcases tb0 with _ | _ <;> rcases tb with _ | hg <;>
    simp only [tableNew, List.not_mem_nil] at h
  exact ⟨hg, rfl, h⟩

/-- **A live block of the call's own is live.** -/
theorem Sofar.live_of_lv (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ lv) : x ∈ σ.live :=
  (h.swap x).mpr (.inr (List.mem_append_left _ hx))

/-- **A block of the call's own is none of the `TABLE` built since the entry** (`fresh`: it is
apart from `TABLE`'s blocks). -/
theorem Sofar.not_tableNew (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ lv) (hpos : 0 < x.2) :
    x ∉ tableNew c.tb0 tb := fun ht ↦ by
  obtain ⟨hg, rfl, hb⟩ := mem_tableNew ht
  have := ((h.fresh x hx).2.2.1 x (List.mem_singleton_self _)).2 hg rfl x hb
  unfold Apart at this
  omega

/-- **What the call writes itself is what the postcondition allows**: its stack, the objects and
the caller's blocks (`W`), the blocks handed out since the entry (the runtime's, unmapped or the
caller's then). -/
theorem Sofar.wable_same (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : Wable c lv p) :
    c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨ TableMem tb p ∨
      (c.m0.dmem.get? p).isNone := by
  rcases hp with hs | ⟨r, hr, hin⟩
  · exact .inr (.inl hs)
  rcases List.mem_append.mp hr with hr | hr
  · exact .inr (.inr (.inl (.inl ⟨r, List.mem_append_left _ hr, hin⟩)))
  rcases h.handed r hr with hb | hb
  · exact .inr (.inr (.inl (.inl ⟨r, List.mem_append_right _ hb, hin⟩)))
  obtain ⟨hi, he⟩ := eq_add_of_inRange hin
  obtain ⟨h1, -, -⟩ := hb.2.2 _ hi
  rw [he] at h1
  rcases h1 with h1 | h1 | ⟨r', hr', hin'⟩
  · exact .inl h1
  · exact .inr (.inr (.inr (.inr h1)))
  · exact .inr (.inr (.inl (.inl ⟨r', List.mem_append_right _ hr', hin'⟩)))

/-- **A read-only byte is quiet**: data memory the runtime does not own, off the call's stack, none the call
writes itself. -/
theorem Sofar.ro_quiet (h : Sofar c σ lv tb d) {q : BitVec 64} (hq : RoByte c q) :
    ¬ σ.own q ∧ (d.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ ¬ Wable c lv q := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -, -⟩ := h.image q hq
  have hn : ¬ (c.m0.dmem.get? q).isNone := fun hn ↦ by
    rw [Option.isNone_iff_eq_none.mp hn] at h2
    exact absurd h2 (by simp)
  have src : ¬ (c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q) := fun hs ↦
    hs.elim h1 fun hs ↦ hs.elim hn fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hin⟩
  refine ⟨fun ho ↦ src (h.own q ho), h.kept q h2, h3, ?_⟩
  rintro (hs | ⟨r, hr, hin⟩)
  · refine h3 ?_
    unfold scratch InRange at hs
    unfold scratchRet InRange
    omega
  rcases List.mem_append.mp hr with hr | hr
  · exact h4 ⟨r, List.mem_append_left _ hr, hin⟩
  rcases h.handed r hr with hb | hb
  · exact src (.inr (.inr ⟨r, hb, hin⟩))
  · obtain ⟨hi, he⟩ := eq_add_of_inRange hin
    have h5 := (hb.2.2 _ hi).1
    rw [he] at h5
    exact src h5

/-- `DispOff` where memory agrees on what the pool's environment reads. -/
theorem DispOff.agree (h : DispOff c d) (hrd : ∀ q, c.E.reads (c.virt d) q → d'.get? q = d.get? q) :
    DispOff c d' :=
  ⟨fun q hq hw ↦ h.1 q hq (c.E.writes_frame (c.virt d) (c.virt d') hrd q hw),
    fun q hq hr ↦ h.2 q hq ((c.E.reads_frame (c.virt d) (c.virt d') hrd q).mp hr)⟩

/-- `Sofar.image` where memory agrees on the read-only bytes. -/
theorem Sofar.image_agree (h : Sofar c σ lv tb d) (hag : ∀ q, RoByte c q → d'.get? q = d.get? q) :
    ∀ q, RoByte c q → Static0 c q ∧ ¬ TableMem tb q ∧ d'.get? q = c.m0.dmem.get? q := fun q hq ↦
  have ⟨h1, h2, h3⟩ := h.image q hq
  ⟨h1, h2, (hag q hq).trans h3⟩

/-- **`Sofar` across the call's own writes**: memory `d'` agrees with `d` but at bytes `W` the call
writes itself (`Wable`) and keeps `d`'s mapped bytes. -/
theorem Sofar.write (h : Sofar c σ lv tb d) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d') :
    Sofar c σ lv tb d' := by
  have hw : ∀ p, W p → ¬ σ.own p ∧ ¬ TableMem tb p ∧ ¬ c.E.reads (c.virt d) p ∧ OffGot p ∧
      (d.get? p).isSome := fun p hp ↦ h.wOk p (hW p hp)
  have hrd : ∀ q, c.E.reads (c.virt d) q → (c.virt d').dmem.get? q = (c.virt d).dmem.get? q :=
    fun q hq ↦ hso q fun hp ↦ (hw q hp).2.2.1 hq
  have hrf : ∀ q, c.E.reads (c.virt d') q ↔ c.E.reads (c.virt d) q :=
    c.E.reads_frame (c.virt d) (c.virt d') hrd
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi hp ↦ (hw _ hp).2.2.2.1 l hl i hi rfl
  have hhole : HoleKept (c.virt d) (c.virt d') :=
    HoleKept.of_sameOutside (m := c.virt d) (m' := c.virt d') hso fun p hp ↦ (hw p hp).2.2.2.2
  refine ⟨c.rt.inv_frame σ _ _ h.inv fun p hp ↦ hso p fun hW' ↦ (hw p hW').1 hp,
    LiveApart.of_kept h.apart hk, fun p hp ↦ ?_, fun p hp ↦ hk p (h.kept p hp), h.own,
    GotSlots.of_sameOutside h.got hso hgot, h.swap, fun b hb ↦ ?_, fun t ht ↦ ?_,
    h.hole.trans hhole, ?_, h.stackLive,
    RtPre.of_same (m := c.virt d) (m' := c.virt d') h.rtPre rfl hk hso (fun p hp ↦ (hw p hp).1)
      hgot, fun b hb ↦ ?_, h.objsOff, h.objsLive, fun q hq ↦ ?_, fun p hp ↦ ?_,
    fun q hq ↦ h.tabReads q ((hrf q).mp hq), h.tabSrc,
    h.image_agree fun q hq ↦ hso q fun hp ↦ (h.ro_quiet hq).2.2.2 (hW q hp), h.dispOff.agree hrd⟩
  · by_cases hp' : W p
    · exact absurd (h.wable_same (hW p hp')) hp
    · rw [hso p hp']
      exact h.same p hp
  · rcases h.handed b hb with hb' | hb'
    · exact .inl hb'
    · exact .inr ⟨fun i hi ↦ hk _ (hb'.1 i hi), hb'.2⟩
  · obtain ⟨h1, h2, h3⟩ := h.table t ht
    exact ⟨DlogTableAt.of_agree h1 hk fun p hp ↦ hso p fun hW' ↦ (hw p hW').2.1 hp, h2, h3⟩
  · exact c.E.keep σ σ (c.virt d) (c.virt d') c.threads h.pool hk hrd (fun b _ _ ↦ by assumption)
      (fun b hb hn ↦ absurd hb hn) (fun q _ ho ↦ .inl ho) hhole
  · obtain ⟨h1, h2, h3, h4⟩ := h.fresh b hb
    exact ⟨h1, fun hn ↦ h2 (c.E.needs_frame (c.virt d) (c.virt d') b hrd hn), h3,
      fun q hq ↦ h4 q ((hrf q).mp hq)⟩
  · obtain ⟨h1, h2, h3⟩ := h.reads q ((hrf q).mp hq)
    exact ⟨h1, h2, hk _ h3⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.wOk p hp
    exact ⟨h1, h2, fun hq ↦ h3 ((hrf p).mp hq), h4, hk _ h5⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
