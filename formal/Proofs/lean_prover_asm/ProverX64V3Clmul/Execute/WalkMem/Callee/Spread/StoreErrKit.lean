module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkKit

/-!
# `Mem::spread` (x86-64): the invariant after a call that hands out an error's block

`SInv.callPost`: after a call on the `Mem` from the body (RSP at the frame's base) that writes the
`Mem`, the frame's bytes `Wc` and hands out the blocks `eb` (none or one, each positive, none of the
`Mem`'s), `TABLE` as it was: the invariant with `eb` among `spread`'s own; the frame but `Wc`,
`spread`'s own blocks and the result kept.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' not_isNone_of_isSome scratch_iff
  apart_of_pairwise)
open ProverX64V3Clmul.Execute.SegWalk (not_own_of_live errBytes handed_byte)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow babyTable)

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m m' : MachineData}

/-- **After a call that hands out an error's block**: see the module's doc. -/
theorem SInv.callPost (h : SInv c s tmp m) (hP : c.Pre) (hr : rspOf m = c.F) {x' : Mem GPow}
    {Wc : BitVec 64 → Prop} (hWc : ∀ q, Wc q → scratch c.m0 c.T q) {eb : List Region}
    {ret : MemHdrs → MachineData → Prop}
    (hp : MemCallPost c.rt c.S s.σ c.ma s.hm s.x s.tb x' Wc eb ret m m')
    (heb : ∀ hm', ret hm' m' → (eb = [] ∨ ∃ b, eb = [b]) ∧ (∀ b ∈ eb, 0 < b.2) ∧
      ∀ b ∈ eb, b ∉ hm'.blocks x')
    (htb : ∀ hm' σ' tb', ret hm' m' → DlogTableAt σ' m'.dmem tb' → TableStep s.tb tb' →
      tb' = s.tb) (hg : x'.g = s.x.g) :
    ∃ σ' hm', SInv c ⟨σ', hm', x', s.tb⟩ (tmp ++ eb) m' ∧ ret hm' m' ∧ SavedRegs m m' ∧
      (∀ o, 8 ≤ o → o < frameBytes → ¬ Wc (c.F + BitVec.ofNat 64 o) →
        m'.dmem.get? (c.F + BitVec.ofNat 64 o) = m.dmem.get? (c.F + BitVec.ofNat 64 o)) ∧
      ∀ q, InRegions tmp q ∨ InRange c.out errBytes q → m'.dmem.get? q = m.dmem.get? q := by
  have hF0 := hP.F_toNat
  have hT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  have hsub := hP.sub_frame hr
  have hB := h.bheld
  have H := h.held
  have hla := h.step.frame.2.2.1
  have hnotM : ∀ b ∈ tmp, b ∉ s.hm.blocks s.x := fun b hb hbM ↦ by
    have h1 := (h.tmpLive b hb).2.2 b (List.mem_cons_of_mem _ hbM)
    have h2 := (h.tmpLive b hb).2.1
    unfold Apart at h1; omega
  obtain ⟨σ', hm', tb', hs, hsv, hdf, hkept, hheld, hmask, hret, hhand, hthand, hrp⟩ :=
    BStep.of_memPost (O := tmp) (fun b hb ↦ ⟨(h.tmpLive b hb).1, hnotM b hb⟩) hp
  have htb' : tb' = s.tb := htb hm' σ' tb' hret hheld.table hs.table
  subst htb'
  obtain ⟨heb1, hebpos, hebM⟩ := heb hm' hret
  have hfr : Frame c.rt s.σ σ' (scratch m c.S)
      (fun p ↦ MemW c.ma s.hm s.x p ∨ Wc p ∨ TableMem s.tb p) m m' :=
    Frame.of_postRel hrp fun _ ⟨b, hb, h⟩ ↦
      .inl ⟨b, List.mem_cons_of_mem _ hb, h⟩
  have hla' := hrp.2.2.1
  -- A byte the run's start did not own, mapped, none of the `Mem`'s blocks, is none of a handed
  -- block's.
  have notHanded : ∀ b : Region, Handed c.S s.σ σ' (InRegions (s.hm.blocks s.x)) m m' b.1 b.2 →
      ∀ q, InRange b.1 b.2 q → ¬ s.σ.own q → (m.dmem.get? q).isSome →
      ¬ InRegions (s.hm.blocks s.x) q → False := fun b hh q hq ho hmap hM ↦ by
    rcases (handed_byte hh hq).1 with h1 | h1 | h1
    · exact ho h1
    · exact not_isNone_of_isSome hmap h1
    · exact hM h1
  -- Bytes of `spread`'s own blocks.
  have tbyte : ∀ q, InRegions tmp q → ¬ s.σ.own q ∧ (m.dmem.get? q).isSome ∧
      ¬ MemW c.ma s.hm s.x q ∧ ¬ TableMem s.tb q ∧ ¬ scratchRet c.m0 c.T q := by
    rintro q ⟨b, hb, hqb⟩
    have hbl := (h.tmpLive b hb).1
    obtain ⟨hf, ht⟩ := h.tmp_off hP hb hqb
    exact ⟨not_own_of_live hla hbl hqb,
      isSome_of_mapped' (h.off_held hP (List.mem_append_right _ hb)).1 hqb,
      fun hw ↦ hf (.inl hw), ht, fun hs ↦ src_not_stack hs (h.src hP (List.mem_append_right _ hb) hqb)⟩
  have sbyte : ∀ q, scratchRet c.m0 c.T q → ¬ MemW c.ma s.hm s.x q ∧ ¬ TableMem s.tb q := by
    intro q hq
    obtain ⟨-, hreg, hma, -, ht⟩ := h.stack_off hP hq
    refine ⟨?_, ht⟩
    rintro ⟨r, hr, hqr⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hma hqr
    · exact hreg ⟨r, List.mem_append_left _ hr, hqr⟩
  have obyte : ∀ q, InRange c.out errBytes q → ¬ MemW c.ma s.hm s.x q ∧ ¬ TableMem s.tb q ∧
      ¬ scratchRet c.m0 c.T q := by
    intro q hq
    obtain ⟨-, -, hf, ht, -⟩ := h.wbyte hP (.inr (.inr hq))
    obtain ⟨-, honw, -, -, hoap⟩ := hP.2.1
    exact ⟨fun hw ↦ hf (.inl hw), ht,
      not_inRange_of_apart' honw (Calib.frame_noWrap hP.1.rt.1) hoap hq⟩
  have hA : ∀ o, 8 ≤ o → o < frameBytes → ¬ Wc (c.F + BitVec.ofNat 64 o) →
      m'.dmem.get? (c.F + BitVec.ofNat 64 o) = m.dmem.get? (c.F + BitVec.ofNat 64 o) := by
    intro o h8 ho hW
    have hnw : c.F.toNat + 360 ≤ 2 ^ 64 := hP.base.frameNw
    have hq : InRange c.F frameBytes (c.F + BitVec.ofNat 64 o) := SegWalk.inRange_of_lt _ ho
    have hsr := hP.frame_in hq
    have hqN : (c.F + BitVec.ofNat 64 o).toNat = c.F.toNat + o :=
      KeccakGkr.toNat_add_of_lt (by unfold frameBytes at ho; omega)
    refine hfr.get_eq (h.stack_off hP hsr).1 (fun hs ↦ ?_) (fun hg ↦ ?_)
      ((h.base hP).frame o ho)
    · rw [scratch_iff (by rw [hr]; omega), hqN, hr] at hs; omega
    · rcases hg with hg | hg | hg
      · exact (sbyte _ hsr).1 hg
      · exact hW hg
      · exact (sbyte _ hsr).2 hg
  have hkeep : ∀ q, InRegions tmp q ∨ InRange c.out errBytes q → m'.dmem.get? q = m.dmem.get? q :=
    fun q hq ↦ h.call_own hP hfr hsub.2 hq fun hg ↦ by
      rcases hq with hq | hq
      · obtain ⟨-, -, hM, hTm, hsr⟩ := tbyte q hq
        rcases hg with hg | hg | hg
        · exact hM hg
        · exact hsr (scratchRet_of_scratch (hWc q hg))
        · exact hTm hg
      · obtain ⟨hM, hTm, hsr⟩ := obyte q hq
        rcases hg with hg | hg | hg
        · exact hM hg
        · exact hsr (scratchRet_of_scratch (hWc q hg))
        · exact hTm hg
  -- The live blocks after.
  have htmpL : ∀ b ∈ tmp, b ∈ σ'.live := fun b hb ↦
    (hs.live b).2 (.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))))
  have hebL : ∀ b ∈ eb, b ∈ σ'.live := fun b hb ↦
    (hs.live b).2 (.inr (List.mem_append_left _ (List.mem_append_right _ hb)))
  have hML : ∀ b ∈ hm'.blocks x', b ∈ σ'.live := fun b hb ↦ (hheld.live b hb).1
  -- A handed block is apart from a range not the start's runtime's, mapped, none of the `Mem`'s.
  have hapart : ∀ b : Region, Handed c.S s.σ σ' (InRegions (s.hm.blocks s.x)) m m' b.1 b.2 → 0 < b.2 →
      ∀ a n, 0 < n → NoWrap a n → (∀ q, InRange a n q → ¬ s.σ.own q ∧ (m.dmem.get? q).isSome ∧
        ¬ InRegions (s.hm.blocks s.x) q) → Apart a n b.1 b.2 := fun b hh hpos a n hn hnw hq ↦
    apart_of_notIn hn hpos hnw fun i hi hin ↦ by
      obtain ⟨h1, h2, h3⟩ := hq _ hin
      exact notHanded b hh _ (SegWalk.inRange_of_lt _ hi) h1 h2 h3
  -- `eb`'s blocks are none of `spread`'s own, nor `TABLE`'s.
  have hebT : ∀ b ∈ eb, ∀ t ∈ tmp, b ≠ t := by
    rintro b hb t ht rfl
    rcases hhand b (List.mem_append_right _ hb) with h1 | h1
    · exact hnotM b ht h1
    · have hpos := (h.tmpLive b ht).2.1
      obtain ⟨ho, hmap, hM, -, -⟩ := tbyte _ ⟨b, ht, SegWalk.inRange_of_lt _ hpos⟩
      exact notHanded b h1 _ (SegWalk.inRange_of_lt _ hpos) ho hmap
        fun hw ↦ hM (inRegions_mono (fun r hr ↦ List.mem_cons_of_mem _ hr) hw)
  have hGlive : ∀ g, s.tb = some g → ∀ b ∈ g.blocks babyTable, b ∈ s.σ.live ∧ 0 < b.2 :=
    fun g hg b hb ↦ ⟨(hB.table g hg b hb).1, (hB.table g hg b hb).2.1⟩
  have hebG : ∀ b ∈ eb, ∀ g, s.tb = some g → ∀ t ∈ g.blocks babyTable, b ≠ t := by
    rintro b hb g hg t ht rfl
    obtain ⟨hl, hpos⟩ := hGlive g hg b ht
    rcases hhand b (List.mem_append_right _ hb) with h1 | h1
    · have := (H.offTable b (List.mem_cons_of_mem _ h1)).2 g hg b ht
      unfold Apart at this; omega
    · have hq := SegWalk.inRange_of_lt b.1 hpos
      refine notHanded b h1 _ hq (not_own_of_live hla hl hq) (isSome_of_mapped' (hla.2.2 b hl).1 hq)
        fun ⟨r, hr, hqr⟩ ↦ ?_
      have hap := (H.offTable r (List.mem_cons_of_mem _ hr)).2 g hg b ht
      exact not_inRange_of_apart' (H.disj.1 r (List.mem_cons_of_mem _ hr)) (hla.2.2 b hl).2.1 hap hqr hq
  have hebTab : ∀ b ∈ eb, Apart b.1 b.2 (addrOf tableLabel) tableBytes := by
    intro b hb
    have ht := H.table
    rcases hhand b (List.mem_append_right _ hb) with h1 | h1
    · exact (H.offTable b (List.mem_cons_of_mem _ h1)).1
    · exact apart_symm (hapart b h1 (hebpos b hb) _ _ (by decide) ht.2.1 fun q hq ↦
        ⟨ht.2.2.1 q ⟨_, List.mem_singleton_self _, hq⟩, isSome_of_mapped' ht.1 hq,
          fun ⟨r, hr, hqr⟩ ↦ not_inRange_of_apart' (H.disj.1 r (List.mem_cons_of_mem _ hr)) ht.2.1
            (H.offTable r (List.mem_cons_of_mem _ hr)).1 hqr hq⟩)
  have hebLA : ∀ b ∈ eb, ∀ b' ∈ σ'.live, b ≠ b' → Apart b.1 b.2 b'.1 b'.2 := fun b hb b' hb' hne ↦
    apart_of_pairwise hla'.2.1 (hebL b hb) hb' hne
  have hebMA : ∀ b ∈ eb, ∀ r ∈ memRegions c.ma hm' x', Apart b.1 b.2 r.1 r.2 := by
    intro b hb r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact apart_symm (apart_of_notIn (by show 0 < memBytes; decide) (hebpos b hb)
        (hheld.disj.1 _ List.mem_cons_self) fun i hi hin ↦
          hheld.liveOff b (hebL b hb) _ (SegWalk.inRange_of_lt _ hi) hin)
    · exact hebLA b hb r (hML r hr) fun e ↦ hebM b hb (e ▸ hr)
  have hh2 : BHeld σ' m'.dmem (hm'.blocks x' ++ tmp ++ eb) s.tb := by
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun g hg b hb ↦ ?_⟩
    · have hl : b ∈ σ'.live := by
        simp only [List.mem_append] at hb
        rcases hb with (hb | hb) | hb
        · exact hML b hb
        · exact htmpL b hb
        · exact hebL b hb
      exact ⟨hl, (hla'.2.2 b hl).1, (hla'.2.2 b hl).2.1⟩
    · simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · exact hheld.pos b hb
      · exact (h.tmpLive b hb).2.1
      · exact hebpos b hb
    · obtain ⟨h1, h2, h3⟩ := hB.table g hg b hb
      refine ⟨hheld.tableLive g hg b hb, h2, fun hb' ↦ ?_⟩
      simp only [List.mem_append] at hb'
      rcases hb' with (hb' | hb') | hb'
      · have := (hheld.offTable b (List.mem_cons_of_mem _ hb')).2 g hg b hb
        unfold Apart at this; omega
      · exact h3 (List.mem_append_right _ hb')
      · exact hebG b hb' g hg b hb rfl
  have hstep := (BStep.trans hP.1.rt.2.2.1 hP.1.held.live h.step hB hs hh2
    fun q hq _ ↦ hP.stack0 hq).mono (W' := c.W) (B' := hm'.blocks x' ++ (tmp ++ eb))
    (fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact hq
      · exact .inr (.inl hq)
      · exact .inl (hsub.2 q hq)
      · exact .inl (hWc q hq))
    (fun b ↦ by simp only [List.append_assoc])
  refine ⟨σ', hm', ⟨hstep, hheld, fun i hi ↦ (hkept i hi).trans (h.kept i hi),
    fun h0 ↦ ⟨(h.mask (hmask h0).1).1, (hmask h0).2.trans (h.mask (hmask h0).1).2⟩,
    fun b hb ↦ ?_, ?_, fun r hr ↦ ?_, hdf, hg.trans h.g⟩, hret, hsv, hA, hkeep⟩
  · rcases List.mem_append.mp hb with hb | hb
    · refine ⟨htmpL b hb, (h.tmpLive b hb).2.1, fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (h.tmpLive b hb).2.2 _ List.mem_cons_self
      · rcases hhand r (List.mem_append_left _ hr) with h1 | h1
        · exact (h.tmpLive b hb).2.2 r (List.mem_cons_of_mem _ h1)
        · exact hapart r h1 (hheld.pos r hr) _ _ (h.tmpLive b hb).2.1
            (h.off_held hP (List.mem_append_right _ hb)).2.1 fun q hq ↦ by
              obtain ⟨h1, h2, h3, -, -⟩ := tbyte q ⟨b, hb, hq⟩
              exact ⟨h1, h2, fun hw ↦ h3 (inRegions_mono (fun r hr ↦ List.mem_cons_of_mem _ hr) hw)⟩
    · exact ⟨hebL b hb, hebpos b hb, hebMA b hb⟩
  · refine List.pairwise_append.mpr ⟨h.tmpApart, ?_, fun a ha b hb ↦ ?_⟩
    · rcases heb1 with rfl | ⟨b, rfl⟩
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
    · exact apart_symm (hebLA b hb a (htmpL a ha) (hebT b hb a ha))
  · rcases List.mem_append.mp hr with hr | hr
    · exact h.tmpTable r hr
    · exact ⟨hebTab r hr, fun g hg t ht ↦ hebLA r hr t (hheld.tableLive g hg t ht)
        (hebG r hr g hg t ht)⟩

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
