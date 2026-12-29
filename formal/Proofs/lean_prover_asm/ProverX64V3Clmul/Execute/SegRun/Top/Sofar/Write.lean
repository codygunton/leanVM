module

public import ProverX64V3Clmul.Execute.SegRun.Top.CutsDef
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Runtime.Common

/-!
# `segments::run`'s cuts (x86-64): `Sofar` across the call's own writes

`Sofar.write`: memory that changed only at bytes the call writes itself (`Wable`: its stack, the
objects, its live blocks) and kept its mapped bytes keeps `Sofar`, the runtime unchanged. Every
part's walks between calls use it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.ExecOnce

open ProverX64V3Clmul.Runtime (isNone_of_keptOff LiveApart.of_kept GotSlots.of_sameOutside RtPre.of_same)

public section

variable [Kraken.Labels] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
  {d d' : DataMem}

/-- **A byte unmapped at the cut** was the runtime's or unmapped at the entry, or in the objects' old blocks. -/
theorem Sofar.unmapped (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : (d.get? p).isNone) :
    c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p :=
  (isNone_of_keptOff h.kept hp).elim (fun h ↦ h.imp_right .inr) fun h ↦ .inr (.inl h)

omit [Kraken.Labels] in
/-- A byte that is mapped is not unmapped. -/
theorem isSome_isNone {x : Option UInt8} (h1 : x.isSome) (h2 : x.isNone) : False := by
  cases x <;> simp_all

/-- **What may have been unmapped since the entry still may be** after a step that unmaps only what the runtime
owned or the call's own blocks' bytes. -/
theorem Sofar.kept_step (h : Sofar c σ lv tb d) {R : BitVec 64 → Prop} (hk : KeptOff R d d')
    (hR : ∀ p, R p → c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p) :
    KeptOff (fun p ↦ c.σ0.own p ∨ InRegions c.bl0 p) c.m0.dmem d' := fun p hp hm ↦
  hk p (fun hr ↦ (hR p hr).elim (hp ∘ .inl) fun h' ↦ h'.elim (isSome_isNone hm) (hp ∘ .inr)) (h.kept p hp hm)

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
  refine ⟨fun ho ↦ src (h.own q ho), h.kept q (fun hs ↦ src (hs.imp_right .inr)) h2, h3, ?_⟩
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
    LiveApart.of_kept h.apart hk, fun p hp ↦ ?_, fun p hr hp ↦ hk p (h.kept p hr hp), h.threads, h.own,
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
    exact ⟨DlogTableAt.of_agree h1 fun p hp ↦ hso p fun hW' ↦ (hw p hW').2.1 hp, h2, h3⟩
  · exact c.E.keep σ σ (c.virt d) (c.virt d') c.threads h.pool ⟨rfl, rfl⟩
      (LiveApart.of_kept h.apart hk) hrd (fun b _ _ ↦ by assumption)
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
