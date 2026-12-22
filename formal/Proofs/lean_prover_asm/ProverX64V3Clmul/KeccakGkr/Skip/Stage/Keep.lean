module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Checks
public import ProverX64V3Clmul.KeccakGkr.Skip.StageSpec

/-!
# What the staging keeps of memory (x86-64)

`SKept F box d0 d`: memory `d` is `d0` but in the box's first `30016` bytes and in the frame's
bytes outside `StageKeep`, as `StageSpec` states it. It is transitive (`SKept.trans`), and under it
and `Kept` the regions the staging reads are where `StageIn` puts them (`geoOk_of`).

The words of a template read as bytes: a variable word whose variable is a memory word read off
(`var_bytes`), a literal word (`lit_wordAt`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Runtime (WordAt WordAt.of_agree wordOf addrOf)
open ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- **Memory as `StageSpec` keeps it**: `d0`'s but in the box's first `30016` bytes and in the
frame's bytes outside `StageKeep`. -/
def SKept (F box : BitVec 64) (d0 d : DataMem) : Prop :=
  ∀ p, ¬ InRange box 30016 p → ¬ (InRange (F - 8#64) 33896 p ∧ ¬ StageKeep F p) → d.get? p = d0.get? p

/-- The staging's regions of a run's start. -/
def geoOf (F box blk : BitVec 64) (wb : ℕ → BitVec 64) : Geo := ⟨F, box, blk, wb⟩

end

public section

theorem SKept.refl (F box : BitVec 64) (d : DataMem) : SKept F box d d := fun _ _ _ ↦ rfl

theorem SKept.trans {F box : BitVec 64} {d0 d1 d2 : DataMem} (h1 : SKept F box d0 d1)
    (h2 : SKept F box d1 d2) : SKept F box d0 d2 := fun p ha hb ↦ (h2 p ha hb).trans (h1 p ha hb)

theorem Kept.trans' {d0 d1 d2 : DataMem} (h1 : Kept d0 d1) (h2 : Kept d1 d2) : Kept d0 d2 :=
  fun p h ↦ h2 p (h1 p h)

/-- Bytes kept: a mapped range stays mapped. -/
theorem Mapped.kept {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) (hk : Kept d d') :
    Mapped d' a n := fun i hi ↦ hk _ (h i hi)

/-- Two ranges apart when no byte of one is in the other. -/
theorem apart_of_notIn {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) : Apart a n b n' := by
  unfold Apart
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨hc1, hc2⟩ := hc
  by_cases hab : a.toNat ≤ b.toNat
  · have := h 0 (by omega)
    unfold InRange at this
    rw [show b + BitVec.ofNat 64 0 = b by simp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)] at this
    omega
  · have := h (a.toNat - b.toNat) (by omega)
    unfold InRange at this
    have he : b + BitVec.ofNat 64 (a.toNat - b.toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    rw [he, BitVec.sub_self] at this
    simp at this
    omega

/-- A range inside another one, at an offset. -/
theorem Apart.sub_left {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') {o l : Nat} (hl : o + l ≤ n)
    (hl0 : 0 < l) (ha : a.toNat + n ≤ 2 ^ 64) : Apart (a + BitVec.ofNat 64 o) l b n' := by
  unfold Apart at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem Apart.symm' {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := by
  unfold Apart at h ⊢; omega

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- The frame's base, `8` above the frame's bytes. -/
theorem frame_base {F : BitVec 64} (hN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0) :
    (F - 8#64).toNat = F.toNat - 8 ∧ 8 ≤ F.toNat := by
  by_cases h : 8 ≤ F.toNat
  · exact ⟨by rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp, h⟩
  · exfalso
    rw [BitVec.toNat_sub] at hN
    simp at hN
    omega

omit [Kraken.Labels] in
/-- The frame's region of the staging, at `F` (`6304` bytes), inside the frame's bytes. -/
theorem frame_in {F : BitVec 64} (hN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0)
    {i : Nat} (hi : i < 33888) : F + BitVec.ofNat 64 i = (F - 8#64) + BitVec.ofNat 64 (8 + i) := by
  obtain ⟨h1, h2⟩ := frame_base hN hal
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), h1]
  omega


omit [Kraken.Labels] in
theorem InRange.mono {a p : BitVec 64} {n n' : Nat} (h : InRange a n p) (hn : n ≤ n') : InRange a n' p := by
  unfold InRange at *; omega

omit [Kraken.Labels] in
/-- A byte of the staging's frame region is one of the frame's bytes. -/
theorem inRange_frame {F p : BitVec 64} (hN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0)
    (h : InRange F 6304 p) : InRange (F - 8#64) 33896 p := by
  obtain ⟨h1, h2⟩ := frame_base hN hal
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  rw [h1]
  omega

/-- The constants' bytes are kept. -/
theorem SKept.const {F box : BitVec 64} {d0 d : DataMem} (hs : SKept F box d0 d)
    (hfr : ∀ p, SkipConstFp p → ¬ InRange (F - 8#64) 33896 p ∧ ¬ InRange box 30112 p) {p : BitVec 64}
    (hp : SkipConstFp p) : d.get? p = d0.get? p :=
  hs p (fun h ↦ (hfr p hp).2 (InRange.mono h (by norm_num))) fun h ↦ (hfr p hp).1 h.1

/-- **The staging's regions** where `StageIn` puts them, in memory kept as `StageSpec` says. -/
theorem geoOk_of {m0 : MachineData} {F box blk : BitVec 64} {wb : ℕ → BitVec 64} {sb : SkipBlock}
    {block : ℕ → BitVec 64} (hin : StageIn m0 F box blk wb sb block) {d : DataMem}
    (hs : SKept F box m0.dmem d) (hk : Kept m0.dmem d) : GeoOk (geoOf F box blk wb) d := by
  obtain ⟨hfb1, hfb2⟩ := frame_base hin.frN hin.frAl
  have hfrM : Mapped m0.dmem F 6304 := fun i hi ↦ by
    rw [frame_in hin.frN hin.frAl (by omega)]; exact hin.frM _ (by omega)
  have hfrN : NoWrap F 6304 := by have := hin.frN; unfold NoWrap; omega
  have hcM : ∀ n ∈ lcpiNs, Mapped m0.dmem (addrOf (lcpi n)) (lcpiSize n) := fun n hn i hi ↦ by
    rw [(hin.consts.1 n hn).1 i hi]; rfl
  have hcN : ∀ n ∈ lcpiNs, NoWrap (addrOf (lcpi n)) (lcpiSize n) := fun n hn ↦ (hin.consts.1 n hn).2.1
  have hcpos : ∀ n ∈ lcpiNs, 0 < lcpiSize n := by decide
  -- The frame and the box apart from the constants.
  have hfc : ∀ n ∈ lcpiNs, Apart F 6304 (addrOf (lcpi n)) (lcpiSize n) := fun n hn ↦
    apart_of_notIn (by norm_num) (hcpos n hn) fun i hi h ↦
      (hin.constFr _ (.inl ⟨n, hn, by unfold InRange; rw [add_sub_cancel_left, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hcN n hn; unfold NoWrap at this; omega)]; exact hi⟩)).1
        (inRange_frame hin.frN hin.frAl h)
  have hbc : ∀ n ∈ lcpiNs, Apart box 30112 (addrOf (lcpi n)) (lcpiSize n) := fun n hn ↦
    apart_of_notIn (by norm_num) (hcpos n hn) fun i hi h ↦
      (hin.constFr _ (.inl ⟨n, hn, by unfold InRange; rw [add_sub_cancel_left, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hcN n hn; unfold NoWrap at this; omega)]; exact hi⟩)).2 h
  have hfB : Apart F 6304 box 30112 := by
    have := Apart.sub_left hin.frBox (o := 8) (l := 6304) (by norm_num) (by norm_num) hin.frN
    rwa [show F - 8#64 + BitVec.ofNat 64 8 = F by bv_omega] at this
  have hfW : ∀ c < 3, Apart F 6304 (wb c) 12800 := fun c hc ↦ by
    have := Apart.sub_left (hin.frW c hc) (o := 8) (l := 6304) (by norm_num) (by norm_num) hin.frN
    rwa [show F - 8#64 + BitVec.ofNat 64 8 = F by bv_omega] at this
  have hfK : Apart F 6304 blk 102400 := by
    have := Apart.sub_left hin.frBlk (o := 8) (l := 6304) (by norm_num) (by norm_num) hin.frN
    rwa [show F - 8#64 + BitVec.ofNat 64 8 = F by bv_omega] at this
  have hjt : ∀ t < 2, Apart F 6304 (jtAddr t) 16 ∧ Apart box 30112 (jtAddr t) 16 := fun t ht ↦ by
    have hN := (hin.consts.2.2 t ht).2
    have hfp : ∀ i < 16, SkipConstFp (jtAddr t + BitVec.ofNat 64 i) := fun i hi ↦ .inr ⟨t, ht, by
      unfold InRange; rw [addrOf_skipJt, add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi⟩
    exact ⟨apart_of_notIn (by norm_num) (by norm_num) fun i hi h ↦ (hin.constFr _ (hfp i hi)).1 (inRange_frame hin.frN hin.frAl h),
      apart_of_notIn (by norm_num) (by norm_num) fun i hi h ↦ (hin.constFr _ (hfp i hi)).2 h⟩
  have hboxN := hin.boxN
  unfold NoWrap at hboxN
  have hhdr : ∀ c < 3, ∀ t < 3, ∀ i < 8, d.get? (hdrAddr box c t + BitVec.ofNat 64 i) =
      m0.dmem.get? (hdrAddr box c t + BitVec.ofNat 64 i) := fun c hc t ht i hi ↦ by
    have he : hdrAddr box c t + BitVec.ofNat 64 i = box + BitVec.ofNat 64 (30016 + 24 * c + 8 * t + i) := by
      rw [hdrAddr, addr_add]
    rw [he]
    refine hs _ (fun h ↦ ?_) fun h ↦ not_inRange_of_apart hin.frN hin.boxN hin.frBox (by omega) h.1
    unfold InRange at h
    rw [add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    omega
  refine ⟨fun e he ↦ ?_, fun i hi j hij a b ha hb ↦ ?_, hin.frAl, hin.boxAl, fun n hn ↦ ⟨fun i hi ↦ ?_,
    (hin.consts.1 n hn).2.2⟩, fun c hc ↦ ⟨?_, ?_⟩, fun t ht ↦ ⟨Mapped.kept (hin.consts.2.2 t ht).1 hk,
    (hin.consts.2.2 t ht).2, hjt t ht⟩, fun t ht j hj ↦ ?_⟩
  · simp only [slayAt, geoOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at he
    rcases he with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, hn, rfl⟩
    · exact ⟨Mapped.kept hfrM hk, hfrN⟩
    · exact ⟨Mapped.kept hin.boxM hk, hin.boxN⟩
    · exact ⟨Mapped.kept (hin.wM 0 (by decide)).1 hk, (hin.wM 0 (by decide)).2⟩
    · exact ⟨Mapped.kept (hin.wM 1 (by decide)).1 hk, (hin.wM 1 (by decide)).2⟩
    · exact ⟨Mapped.kept (hin.wM 2 (by decide)).1 hk, (hin.wM 2 (by decide)).2⟩
    · exact ⟨Mapped.kept hin.blkM hk, hin.blkN⟩
    · exact ⟨Mapped.kept (hcM n hn) hk, hcN n hn⟩
  · have hb' : j < 6 ∨ ∃ n ∈ lcpiNs, b = (addrOf (lcpi n), lcpiSize n) := by
      by_cases hj : j < 6
      · exact .inl hj
      · right
        rw [show j = 6 + (j - 6) by omega, slayAt_lcpi] at hb
        obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hb
        exact ⟨n, List.mem_of_getElem? hn, rfl⟩
    interval_cases i <;> simp only [slayAt, geoOf, List.cons_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq] at ha <;> subst ha <;>
      rcases hb' with hj | ⟨n, hn, rfl⟩
    · interval_cases j <;> simp [slayAt, geoOf] at hb hij <;> subst hb <;>
        (first | exact hfB | exact hfW 0 (by decide) | exact hfW 1 (by decide) | exact hfW 2 (by decide) | exact hfK)
    · exact hfc n hn
    · interval_cases j <;> simp [slayAt, geoOf] at hb hij <;> subst hb <;>
        (first | exact Apart.symm' hfB | exact hin.boxW 0 (by decide) | exact hin.boxW 1 (by decide) | exact hin.boxW 2 (by decide) | exact hin.boxBlk)
    · exact hbc n hn
  · have hN := (hin.consts.1 n hn).2.1
    unfold NoWrap at hN
    have hr : InRange (addrOf (lcpi n)) (lcpiBytes n).length (addrOf (lcpi n) + BitVec.ofNat 64 i) := by
      unfold InRange
      rw [add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    rw [SKept.const hs hin.constFr (.inl ⟨n, hn, hr⟩)]
    exact (hin.consts.1 n hn).1 i hi
  · exact WordAt.of_agree (hin.hdr c hc).1 fun i hi ↦ hhdr c hc 1 (by decide) i hi
  · exact WordAt.of_agree (hin.hdr c hc).2 fun i hi ↦ hhdr c hc 2 (by decide) i hi
  · obtain ⟨v, hw, he⟩ := hin.consts.2.1 t ht j hj
    have hN := (hin.consts.2.2 t ht).2
    unfold NoWrap at hN
    refine ⟨v, WordAt.of_agree hw fun i hi ↦ SKept.const hs hin.constFr (.inr ⟨t, ht, ?_⟩), he⟩
    unfold InRange
    rw [addrOf_skipJt, addr_add, add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

end

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
