module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Start
import ProverAsm.Heavy

/-!
# After a dispatch: the dispatcher's context again (x86-64)

`headInv_done`: at a dispatch's end (`AtDoneK`, the pool's path or the inline one), the context that a
dispatch asks at its head (`HeadInv`) holds again, with the runtime and the scratches' lines the
dispatch left. So the next dispatch of the function can start from it.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.Skip

public section

section
variable [Kraken.Labels] {K : DispSite} {c : DispCtx} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
  {d0 : MachineData}

/-- A scratch's cell is not `IN_TASK` and none of the pool's memory. -/
@[expose] def CellsOff (c : DispCtx) (d : DataMem) : Prop :=
  ∀ i < c.X.T, ∀ p, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes p →
    p ≠ c.X.it ∧ ¬ PoolMem c.X.p c.X.wp c.X.T d p

/-- The bytes a dispatch's frame facts name: the stack and the fixed shared bytes are data memory, none the
runtime's, in no line. -/
theorem HeadInv.plain (hI : HeadInv K c σ lines d0) {q : BitVec 64} (hq : K.Stk c q ∨ c.X.Fixed d0.dmem q) :
    (d0.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      ∀ i < c.X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
  rcases hq with hq | hq
  · exact ⟨hI.stkMapped q hq, hI.stkOwn q hq, fun i hi h ↦ hI.stackX q hq (.inl (.inr (.inr ⟨i, hi, h⟩)))⟩
  · have hs := DispPool.shared_of_fixed (lines := lines) hq
    exact ⟨hI.mapped q hs, (hI.own q hs).1, fun i hi h ↦ hI.linesApart i hi q h hq⟩

end

section
variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σ σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {d0 : MachineData} {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
  {st : MachineState}

/-- **The dispatcher's context at a dispatch's end.** -/
theorem headInv_done (hI : HeadInv K c σ lines d0) (h : AtDoneK K k c σ lines Bf Val d0 σ' lines' st)
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q) (hcells : CellsOff c d0.dmem)
    (hcellStk : ∀ i < c.X.T, ∀ p, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes p → ¬ K.Stk c p)
    (hvt : ∀ i < 8, ¬ σ.own (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
      ¬ Bf (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i))
    (hslots : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ K.fsz) :
    HeadInv K c σ' lines' st.data := by
  obtain ⟨m, m', -, hoff, D⟩ := h.eff
  obtain ⟨hrt', htls', hln, hlv, hown', hnl, hth⟩ := D.step
  have hf := hI.fr
  -- the plain bytes stay plain
  have hpl : ∀ q, K.Stk c q ∨ c.X.Fixed d0.dmem q → (m'.dmem.get? q).isSome ∧ (st.data.dmem.get? q).isSome ∧
      ¬ σ'.own q ∧ ¬ RtMem σ c.X.T lines m.dmem q := fun q hq ↦ by
    obtain ⟨h1, h2, h3⟩ := HeadInv.plain hI hq
    have hm := D.k1 q h1
    have hr : ¬ RtMem σ c.X.T lines m.dmem q := by
      rintro (h' | h' | ⟨i, hi, h'⟩)
      · exact h2 h'
      · exact not_isNone_of_isSome hm h'
      · exact h3 i hi h'
    have hm' := D.k2 q hr hm
    exact ⟨hm', D.k3 q hm', fun ho ↦ hr (hown' q ho), hr⟩
  have hpub : ∀ q, PubSet K c d0 q → K.Stk c q ∨ c.X.Fixed d0.dmem q := by
    rintro q (hq | hq | hq | hq)
    · exact .inr (.inr (.inl (by subst hq; unfold InRange; simp)))
    · exact .inl (hf.frame_stk hq)
    · exact .inr (.inl hq)
    · exact .inl (hf.out_stack hq).1
  have hgotP : ∀ q, PubSet K c d0 q → GotApart q 1 := by
    have hstk : ∀ q, K.Stk c q → GotApart q 1 := fun q hq l hl i hi hin ↦ by
      have he : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
      exact hI.stkGot l hl i hi (he ▸ hq)
    rintro q (hq | hq | hq | hq)
    · exact hI.got (.inl hq)
    · exact hstk q (hf.frame_stk hq)
    · exact hI.got (.inr hq)
    · exact hstk q (hf.out_stack hq).1
  have hpm : ∀ q, PoolMem c.X.p c.X.wp c.X.T st.data.dmem q ↔ PoolMem c.X.p c.X.wp c.X.T d0.dmem q :=
    poolMem_congr_of D.arr
  have hfix : ∀ q, c.X.Fixed st.data.dmem q ↔ c.X.Fixed d0.dmem q := fun q ↦ by
    unfold DispPool.Fixed; rw [hpm]
  have hRT : RtAt c.rt σ' st.data.dmem := by
    obtain ⟨hinv, hla, hgs⟩ := hrt'
    exact ⟨c.rt.inv_frame σ' _ _ hinv fun q hq ↦ D.s3 q fun h' ↦ (hpl q (hpub q h')).2.2.1 hq,
      LiveApart.of_kept hla D.k3, GotSlots.of_sameOutside hgs D.s3 fun l hl i hi h' ↦
        gotApart_ne (hgotP _ h') hl hi rfl⟩
  -- the scratches' lines
  have hlnF : ∀ i < c.X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      ¬ (K.Stk c q ∨ c.X.Fixed d0.dmem q) := fun i hi q hq hq' ↦ (hpl q hq').2.2.2 (hln i hi q hq)
  have hlnP : ∀ i < c.X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      (st.data.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1 := fun i hi q hq ↦ by
    have h0 : 0 < (lines' i).2 := by
      by_contra h0
      have : (lines' i).2 = 0 := by omega
      unfold lineBlock InRange at hq
      rw [this, Nat.mul_zero] at hq
      omega
    have hl := (htls' i hi).2.1 h0
    obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hq
    refine ⟨(hRT.2.1.2.2 _ hl).1 j hj, hRT.2.1.1 _ hl j hj, fun l hl' i' hi' hin ↦ ?_⟩
    obtain ⟨i'', hi'', he⟩ := Skip.eq_add_of_inRange hin
    obtain rfl : i'' = 0 := by omega
    exact hRT.2.2.2.1 _ hl l hl' i' hi' (by rw [he, BitVec.add_zero]; exact hq)
  have hsh : ∀ q, c.X.Shared lines' st.data.dmem q → c.X.Fixed d0.dmem q ∨
      ∃ i < c.X.T, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q := by
    rintro q ((hq | hq | hq) | hq)
    · exact .inl (.inl ⟨hq.1, (hpm q).mp hq.2⟩)
    · exact .inl (.inr (.inl hq))
    · exact .inr hq
    · exact .inl (.inr (.inr hq))
  -- the statics and `WORKER_ID` are the head's
  have hW : ∀ q, ¬ K.Stk c q → q ≠ c.X.it → ¬ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) → ¬ DispW K c d0 q := by
    rintro q h1 h2 h3 (h' | h' | ⟨s, hs, h'⟩ | h' | h')
    · exact h2 h'
    · exact h1 (hf.frame_stk (low_frame hf h'))
    · obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange h'
      rw [add_add_ofNat] at h1
      exact h1 (hf.frame_stack (by have := hslots s hs; omega))
    · exact h3 h'
    · exact h1 (hf.out_stack h').1
  have hkeep : ∀ q, ¬ K.Stk c q → q ≠ c.X.it → ¬ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) → ¬ Bf q →
      ¬ RtMem σ c.X.T lines d0.dmem q → st.data.dmem.get? q = d0.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦
    h.same.2 q fun h' ↦ h'.elim (hW q h1 h2 h3) fun h' ↦ h'.elim h4 h5
  have hrt0 : ∀ q, c.X.Fixed d0.dmem q → ¬ RtMem σ c.X.T lines d0.dmem q := fun q hq ↦ by
    obtain ⟨h1, h2, h3⟩ := HeadInv.plain (lines := lines) hI (.inr hq)
    rintro (h' | h' | ⟨i, hi, h'⟩)
    · exact h2 h'
    · exact not_isNone_of_isSome h1 h'
    · exact h3 i hi h'
  have hpubB : ∀ q, PubBytes c.X.it c.X.cell q → st.data.dmem.get? q = d0.dmem.get? q := fun q hq ↦ by
    have hfq : c.X.Fixed d0.dmem q := .inr (.inr hq)
    by_cases hit : q = c.X.it
    · subst hit
      rw [D.it]
      have := WordAt.byte hI.pub.inTask (i := 0) (by decide)
      rw [BitVec.add_zero] at this
      rw [this]; rfl
    · refine hkeep q (fun hs ↦ hI.stackX q hs (DispPool.shared_of_fixed hfq)) hit (fun hp ↦ ?_)
        (fun hb ↦ (hBf q hb).2 (DispPool.shared_of_fixed hfq)) (hrt0 q hfq)
      rcases hq with hq | hq | hq
      · exact (hI.pool hp.1).not_statics hp.2 hq
      · exact hit (Skip.eq_of_inRange_one hq)
      · obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hq
        exact (hI.pool hp.1).cellApart j hj hp.2
  refine ⟨hf, fun q hq ↦ (hpl q (.inl hq)).2.1, fun q hq hs ↦ ?_, fun q hq ↦ (hpl q (.inl hq)).2.2.1, hI.stkGot, hRT,
    hI.pub.of_agree hpubB (hpl _ (.inr (.inr (.inl (by unfold InRange; simp))))).2.2.1,
    fun hT ↦ (hI.pool hT).of_pool (D.pool hT).1 (D.arr hT) (fun q hq ↦ (hpl q (.inr (.inl ⟨hT, hq⟩))).2.2.1)
      (D.pool hT).2, fun i hi ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun i hi q hq hf' ↦
      hlnF i hi q hq (.inr ((hfix q).mp hf')), ⟨?_, hI.vt.1.2⟩, fun i hi ↦ ⟨(hI.vt.2 i hi).1, fun hs ↦ ?_⟩⟩
  · rcases hsh q hs with h' | ⟨i, hi, h'⟩
    · exact hI.stackX q hq (DispPool.shared_of_fixed h')
    · exact hlnF i hi q h' (.inl hq)
  · obtain ⟨hsa, hl, hd, hc, ht, hw, hL⟩ := htls' i hi
    refine ⟨ScratchAt.congr hsa (fun j hj ↦ D.k3 _ (hsa.2.2.2.2.2.2.2.1 j hj)) (fun p hp ↦ D.s3 p fun h' ↦ ?_),
      hl, hd, hc, ht, fun p hp ↦ ⟨D.k3 p (hw p hp).1, (hw p hp).2⟩, hL⟩
    obtain ⟨h1, h2⟩ := hcells i hi p hp
    rcases h' with h' | h' | h' | h'
    · exact h1 h'
    · exact hcellStk i hi p hp (hf.frame_stk h')
    · exact h2 h'.2
    · exact hcellStk i hi p hp (hf.out_stack h').1
  · rcases hsh q hq with h' | ⟨i, hi, h'⟩
    · exact ⟨(hpl q (.inr h')).2.2.1, (hI.own q (DispPool.shared_of_fixed h')).2⟩
    · exact ⟨(hlnP i hi q h').2.1, fun _ ↦ (hlnP i hi q h').2.2⟩
  · rcases hsh q hq with h' | ⟨i, hi, h'⟩
    · exact (hpl q (.inr h')).2.1
    · exact (hlnP i hi q h').1
  · refine hI.vt.1.1.of_agree fun i hi ↦ ?_
    obtain ⟨h1, h2⟩ := hI.vt.2 i hi
    refine hkeep _ h1 (fun he ↦ h2 (shared_it he)) (fun hp ↦ h2 (.inl (.inl hp))) (hvt i hi).2 ?_
    rintro (h' | h' | ⟨j, hj, h'⟩)
    · exact (hvt i hi).1 h'
    · exact not_isNone_of_isSome (hI.vt.1.1.1 i hi) h'
    · exact h2 (.inl (.inr (.inr ⟨j, hj, h'⟩)))
  · have h2 := (hI.vt.2 i hi).2
    rcases hsh _ hs with h' | ⟨j, hj, h'⟩
    · exact h2 (DispPool.shared_of_fixed h')
    · rcases hln j hj _ h' with h3 | h3 | ⟨j', hj', h3⟩
      · exact (hvt i hi).1 h3
      · exact not_isNone_of_isSome (D.k1 _ (hI.vt.1.1.1 i hi)) h3
      · exact h2 (.inl (.inr (.inr ⟨j', hj', h3⟩)))

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.headInv_done
