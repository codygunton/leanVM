module

public import ProverX64V3Clmul.Hints.Init.Site

/-!
# `Once::call` has returned, `TABLE` built by this run (x86-64)

`OnceSite.out`: the call from `m`, the closure from its entry `m1` to its return `m2`, and the publication to `m3`, put together, for any run and any view of `TABLE`.
-/

namespace ProverX64V3Clmul.Hints.Init

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints

public section

variable [Host] {C : RunCfg} {V : TableView} {S : Nat} {σ σ' : RtState} {m m1 m2 m3 : MachineData}

/-- **`Once::call`'s outcome from its three parts.** -/
theorem _root_.ProverX64V3Clmul.Hints.OnceSite.out (H : OnceSite C V S σ m) (hTmap : Mapped m.dmem (addrOf tableLabel) tableBytes) {j : Nat} (hj : j ≤ onceFrame)
    (hrsp1 : rspOf m1 = rspOf m - BitVec.ofNat 64 j) (hk21 : Kept m.dmem m1.dmem)
    (hs21 : SameOutside m.dmem m1.dmem fun p ↦ onceFrameAt m p ∨ InRange (addrOf tableLabel) tableBytes p)
    (h1 : C.rt.Inv σ m1.dmem ∧ LiveApart σ m1.dmem ∧ GotSlots σ m1.dmem) {g : GPowHdr}
    (hpost : RtPost C.rt (S + closureFrame) σ σ' (fun p ↦ InRange (rspOf m + 32#64) 8 p ∨ InRange (addrOf tableLabel) (giantOff + 8) p) m1 m2)
    (hbuilt : TableBuilt σ' m2.dmem g) (hnoSlot : NotOwned σ' [(rspOf m + 32#64, 8)]) (hnoT : NotOwned σ' [(addrOf tableLabel, giantOff + 8)])
    (hswap : LiveSwap σ σ' [] (V.new g)) (hhand : HandedAll (S + closureFrame) σ σ' m1 m2 (g.blocks babyTable)) (hsub : ∀ b ∈ V.new g, b ∈ g.blocks babyTable)
    (hr3 : ∀ r, calleeSaved r = true → m3.regs.get64 r = m.regs.get64 r) (hdf3 : m3.df = false) (hk23 : Kept m2.dmem m3.dmem)
    (hw0 : WordAt m3.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 0)
    (hs23 : SameOutside m2.dmem m3.dmem fun p ↦ InRange (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 p ∨ scratch m (S + closureFrame + onceFrame) p)
    (hhk3 : HoleKept m m3) (hseen : V.seen g m3.dmem) : OnceOut C V S σ σ' g m m3 := by
  have hrt : RtPre C.rt (onceStack S) σ m := H.rt
  have hcs := H.consts
  obtain ⟨⟨hTnw, hTown, hTgot⟩, -⟩ := H.tab
  set A := S + closureFrame with hA
  have hN : onceStack S = A + 112 := rfl
  set N := onceStack S with hNdef
  obtain ⟨r0, t, hr0, ht, hTnw', hT, htop, hTap, hZ, hconst⟩ := H.geo
  set T := addrOf tableLabel with hTdef
  have hstkN : (rspOf m - BitVec.ofNat 64 N).toNat = r0 - N := by rw [← hr0]; exact KeccakGkr.toNat_sub_of_le (by rw [hr0]; exact hT)
  have hsr : ∀ p, scratchRet m N p ↔ r0 - N ≤ p.toNat ∧ p.toNat < r0 + 8 := fun p ↦ by
    rw [scratchRet_iff (by omega) (by omega), hr0]
  have hsc : ∀ p, scratch m N p ↔ r0 - N ≤ p.toNat ∧ p.toNat < r0 := fun p ↦ by rw [scratch_iff (by omega), hr0]
  have hTr : ∀ p, InRange T tableBytes p ↔ t ≤ p.toNat ∧ p.toNat < t + 664 := fun p ↦ inRange_num ht hTnw'
  have hTZ : ∀ p, InRange T tableBytes p → p.toNat < r0 - N ∨ r0 + 56 ≤ p.toNat := fun p hp ↦ by rw [hTr] at hp; omega
  have hTown' : ∀ p, InRange T tableBytes p → ¬ σ.own p := fun p hp ↦ hTown p ⟨_, List.mem_singleton_self _, hp⟩
  have hTmap' : ∀ p, InRange T tableBytes p → (m.dmem.get? p).isSome := fun p hp ↦ hTmap.isSome_of_inRange hp
  have hT656T : ∀ p, InRange T (giantOff + 8) p → InRange T tableBytes p := fun p h ↦ by
    unfold InRange at h ⊢; simp only [giantOff, tableBytes] at h ⊢; omega
  have hword : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p → InRange T tableBytes p :=
    fun p hp ↦ inRange_sub (o := onceOff) (by decide) hp
  have hwN : (T + BitVec.ofNat 64 onceOff).toNat = t + 656 := by
    rw [toNat_add_of_lt (by rw [ht]; simp only [onceOff]; omega), ht]
  have hWR : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ↔ t + 656 ≤ p.toNat ∧ p.toNat < t + 656 + 4 :=
    fun p ↦ inRange_num hwN (by omega)
  have hT656 : ∀ p, InRange T (giantOff + 8) p ↔ t ≤ p.toNat ∧ p.toNat < t + (giantOff + 8) :=
    fun p ↦ inRange_num ht (by simp only [giantOff]; omega)
  set slot := rspOf m + 32#64 with hslotdef
  have e32 : slot.toNat = r0 + 32 := by
    show (rspOf m + BitVec.ofNat 64 32).toNat = _
    rw [toNat_add_of_lt (by omega), hr0]
  have hslR : ∀ p, InRange slot 8 p ↔ r0 + 32 ≤ p.toNat ∧ p.toNat < r0 + 32 + 8 := fun p ↦ inRange_num e32 (by omega)
  have hj' : j ≤ 112 := hj
  have hs := H.closure_scratch hr0 hj' hrsp1
  have hF12 := Frame.of_post hpost
  have hF21 : Frame C.rt σ σ (onceFrameAt m) (InRange T tableBytes) m m1 :=
    ⟨fun p _ ↦ hk21 p, h1.1, h1.2.1, fun p hp ↦ hs21 p fun h ↦ hp (h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))),
      fun _ h ↦ .inl h, h1.2.2, rfl, rfl⟩
  have hown2 : ∀ p, ¬ σ.own p → (m.dmem.get? p).isSome → ¬ InRange slot 8 p → ¬ InRange T (giantOff + 8) p → ¬ σ'.own p :=
    fun p h1 h2 h3 h4 ho ↦ by
      rcases hF12.2.2.2.2.1 p ho with h | h | h | h
      · exact h1 h
      · exact not_isNone_of_isSome (hk21 p h2) h
      · exact h3 h
      · exact h4 h
  have hoff23 : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ∨ scratch m (A + onceFrame) p →
      ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRange slot 8 p ∧ ¬ InRange T (giantOff + 8) p := by
    rintro p (h | h)
    · have hin := hword p h
      refine ⟨hTown' p hin, hTmap' p hin, fun hs ↦ ?_, fun h' ↦ ?_⟩
      · rw [hslR] at hs; have := hTZ p hin; omega
      · rw [hWR] at h; rw [hT656] at h'; simp only [giantOff] at h'; omega
    · rw [show scratch m (A + onceFrame) p ↔ _ from hsc p] at h
      obtain ⟨ho, hm⟩ := hZ p (by omega) (by omega)
      refine ⟨ho, hm, fun h' ↦ ?_, fun h' ↦ ?_⟩
      · rw [hslR] at h'; omega
      · have := hTZ p (hT656T p h'); omega
  have hno : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ∨ scratch m (A + onceFrame) p → ¬ σ'.own p := fun p h ↦
    let ⟨h1, h2, h3, h4⟩ := hoff23 p h; hown2 p h1 h2 h3 h4
  have hF23 : Frame C.rt σ' σ' (scratch m N) (InRange (T + BitVec.ofNat 64 onceOff) 4) m2 m3 := by
    refine ⟨fun p _ ↦ hk23 p, C.rt.inv_frame σ' _ _ hF12.2.1 fun p hp ↦ hs23 p fun h ↦ hno p h hp,
      LiveApart.of_kept hF12.2.2.1 hk23, fun p hp ↦ hs23 p fun h ↦ hp (h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)),
      fun _ h ↦ .inl h, GotSlots.of_sameOutside hF12.2.2.2.2.2.1 hs23 (fun l hl i hi h ↦ ?_), rfl, rfl⟩
    rcases h with h | h
    · exact hTgot l hl i hi (hword _ h)
    · exact hrt.2.2.2.2.2 l hl i hi (by
        have h' := (hsc _).1 h
        exact (hsr _).2 ⟨h'.1, by omega⟩)
  have hF : Frame C.rt σ σ' (scratch m N) (fun q ↦ InRange slot 8 q ∨ TableMem (some g) q) m m3 := by
    refine ((hF21.trans hF12).trans hF23).mono ?_ ?_
    · rintro p ((h | h) | h)
      · unfold onceFrameAt at h
        rw [inRange_num (KeccakGkr.toNat_sub_of_le (by simp only [onceFrame]; omega)) (by simp only [onceFrame]; omega)] at h
        simp only [onceFrame] at h
        rw [hsc]; omega
      · have := hs p h; rw [hsc]; omega
      · exact h
    · rintro p ((h | h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inl (hT656T p h))
      · exact .inr (.inl (hword p h))
  have hfr : ∀ q, InRegions (g.blocks babyTable) q → σ.own q ∨ (m.dmem.get? q).isNone := by
    rintro q ⟨b, hb, hin⟩
    obtain ⟨-, -, hall⟩ := hhand b hb
    have := (hall _ hin).1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact this.elim .inl fun h ↦ h.elim (fun h ↦ .inr (isNone_of_kept hk21 h)) False.elim
  have hkT : ∀ p, ¬ σ.own p → (m.dmem.get? p).isSome → (m3.dmem.get? p).isSome := fun p ho hm ↦
    hk23 p (hpost.1.2 p (fun h ↦ h.elim ho id) (hk21 p hm))
  have hla' := hF.2.2.1
  obtain ⟨hg, hgi, hbl, hdj⟩ := hbuilt
  have hag : ∀ p, InRange T (giantOff + 8) p ∨ InRegions (g.blocks babyTable) p → m3.dmem.get? p = m2.dmem.get? p :=
    fun p hp ↦ hs23 p fun h ↦ by
      obtain ⟨h1, h2, -, h4⟩ := hoff23 p h
      exact hp.elim h4 fun hp ↦ (hfr p hp).elim h1 (not_isNone_of_isSome h2)
  refine ⟨hdf3, IndexNewProof.rtPost_of_frame hr3 hF (fun _ h ↦ .inl h) (fun p _ ho hm ↦ hkT p ho hm), hnoSlot,
    ⟨⟨hTnw, fun p ⟨r, hr, hin⟩ ↦ ?_, hTgot⟩, hseen, fun i hi ↦ hkT _ (hTown' _ (inRange_off0 hi)) (hTmap i hi), hw0,
      hg.of_agree fun p hp ↦ hag p (hp.imp (fun h ↦ ?_) id),
      WordAt.of_agreeIn (b := T) (N := giantOff + 8) hgi (Nat.le_refl _) fun p hp ↦ hag p (.inl hp),
      fun b hb ↦ ⟨fun i hi ↦ hk23 _ ((hbl b hb).2.1 i hi), (hbl b hb).2.2, hla'.1 b (hbl b hb).1⟩, hdj.1, hdj.2⟩,
    hfr, hswap, fun b hb ↦ ?_, hhk3⟩
  · rw [List.mem_singleton] at hr; subst hr
    by_cases h656 : InRange T (giantOff + 8) p
    · exact hnoT p (InRegions.of_mem (List.mem_singleton_self _) h656)
    · exact hown2 p (hTown' p hin) (hTmap' p hin) (fun hs ↦ by rw [hslR] at hs; have := hTZ p hin; omega) h656
  · exact Nat.lt_of_lt_of_le (show (p - T).toNat < gpowBytes from h) (by decide)
  · obtain ⟨hmap, hnw, hall⟩ := hhand b (hsub b hb)
    refine ⟨fun i hi ↦ hk23 _ (hmap i hi), hnw, fun i hi ↦ ⟨?_, (hall i hi).2.1, fun hs ↦ ?_⟩⟩
    · exact (hfr _ ⟨b, hsub b hb, inRange_off0 hi⟩).elim .inl fun h ↦ .inr (.inl h)
    · exact (hfr _ ⟨b, hsub b hb, inRange_off0 hi⟩).elim (hrt.2.2.2.1 _ hs) (not_isNone_of_isSome (stackOk_mapped hrt.1 hs))

end

#guard_axioms ProverX64V3Clmul.Hints.OnceSite.out

end ProverX64V3Clmul.Hints.Init
