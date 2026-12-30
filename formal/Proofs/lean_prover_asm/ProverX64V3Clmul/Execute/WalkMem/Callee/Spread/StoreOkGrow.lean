module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkKit

/-!
# `Mem::spread` (x86-64): the invariant across `grow_one` of the stack

`SInv.grown`: `grow_one` of the stack's `RawVecInner` (its 16 bytes at the frame's `32`) moved
the stack's old blocks `ob` (none or one) to the block `b'`, the old one or one handed out; the run's
invariant holds with `b'` for `ob`.

- `SCtx.Pre.frame_scratch`: a range of the frame below the pushes is the call's stack;
- `moved_apart`: a block handed out of the runtime's, unmapped memory or `ob` is apart from a
  range of mapped bytes, none the runtime's, none of `ob`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' not_isNone_of_isSome scratch_iff)
open ProverX64V3Clmul.Execute.SegWalk (not_own_of_live errBytes)
open ProverAsm.Model.Hints (babyTable)

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {m m' : MachineData}

/-- **A range of the frame below the pushes** is the call's stack. -/
theorem SCtx.Pre.frame_scratch (hP : c.Pre) {o n : Nat} (hon : o + n ≤ 352) {q : BitVec 64}
    (hq : InRange (c.F + BitVec.ofNat 64 o) n q) : scratch c.m0 c.T q := by
  have hT := hP.1.rt.1.1
  have hF := hP.F_toNat
  have e : c.T = c.S + 352 := rfl
  have hnw : c.F.toNat + 360 ≤ 2 ^ 64 := hP.base.frameNw
  have h1 : InRange c.F 352 q := inRange_sub hon hq
  rw [Sym.inRange_iff (by omega)] at h1
  rw [scratch_iff hT]
  omega

omit [Kraken.Labels] in
/-- **A block handed out of the runtime's, unmapped memory or `ob`** is apart from a range of
mapped bytes, none the runtime's, none of `ob`. -/
theorem moved_apart {S : Nat} {σ σ' : RtState} {ob : List Region} {b : Region}
    (hh : Handed S σ σ' (InRegions ob) m m' b.1 b.2) (hpos : 0 < b.2) {a : BitVec 64} {n : Nat}
    (hn : 0 < n) (hnw : NoWrap a n)
    (hq : ∀ q, InRange a n q → ¬ σ.own q ∧ (m.dmem.get? q).isSome ∧ ¬ InRegions ob q) :
    Apart a n b.1 b.2 :=
  apart_of_notIn hn hpos hnw fun i hi hin ↦ by
    obtain ⟨h1, h2, h3⟩ := hq _ hin
    rcases (hh.2.2 i hi).1 with h | h | h
    · exact h1 h
    · exact not_isNone_of_isSome h2 h
    · exact h3 h

/-- **`grow_one` of the stack**: its old blocks `ob` (none or one) moved to `b'`, the old one or
one handed out, the `RawVecInner`'s 16 bytes at the frame's `32` given; RSP at the frame's base. -/
theorem SInv.grown {ob mt : List Region} (h : SInv c s (ob ++ mt) m) (hP : c.Pre)
    (hr : rspOf m = c.F) (hob : ob = [] ∨ ∃ o, ob = [o]) {σ' : RtState} {b' : Region}
    (hrp : RtPostRel c.rt c.S s.σ σ' (fun q ↦ InRange (c.F + 32#64) 16 q ∨ InRegions ob q) (InRegions ob) m m')
    (hl : σ'.live = b' :: ob.foldl List.erase s.σ.live)
    (hmv : b' ∈ ob ∨ Handed c.S s.σ σ' (InRegions ob) m m' b'.1 b'.2)
    (hno : NotOwned σ' [(c.F + 32#64, 16)]) (hpos : 0 < b'.2) (hdf : m'.df = false) :
    SInv c { s with σ := σ' } (b' :: mt) m' := by
  have hla := h.step.frame.2.2.1
  have H := h.held
  have hB := h.bheld
  have hsub := hP.sub_frame hr
  have hF0 := hP.F_toNat
  have hT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  have hfr : Frame c.rt s.σ σ' (scratch m c.S) _ m m' := Frame.of_postRel hrp fun _ ↦ .inr
  have hla' := hrp.2.2.1
  have hobT : ∀ o ∈ ob, o ∈ ob ++ mt := fun o ho ↦ List.mem_append_left _ ho
  -- The live blocks after.
  have hmemL : ∀ b, b ∈ ob.foldl List.erase s.σ.live ↔ b ∈ s.σ.live ∧ b ∉ ob := by
    intro b
    rcases hob with rfl | ⟨o, rfl⟩
    · simp
    · show b ∈ s.σ.live.erase o ↔ _
      by_cases hbo : b = o
      · subst hbo
        simp only [List.mem_singleton, not_true_eq_false, and_false, iff_false]
        exact not_mem_erase_self hla.2.1 (h.tmpLive b (hobT b (List.mem_singleton_self _))).2.1
      · rw [List.mem_erase_of_ne hbo]
        simp [hbo]
  have hl' : ∀ b, b ∈ σ'.live ↔ b = b' ∨ (b ∈ s.σ.live ∧ b ∉ ob) := fun b ↦ by
    rw [hl, List.mem_cons, hmemL]
  -- A byte of `ob`: of `spread`'s own.
  have obyte : ∀ q, InRegions ob q → ¬ memFoot c.ma s.hm s.x q ∧ ¬ TableMem s.tb q :=
    fun q ⟨o, ho, hq⟩ ↦ h.tmp_off hP (hobT o ho) hq
  -- A byte of the `RawVecInner`: the frame's.
  have fbyte : ∀ q, InRange (c.F + 32#64) 16 q → scratchRet c.m0 c.T q := fun q hq ↦
    scratchRet_of_scratch (hP.frame_scratch (o := 32) (by decide) hq)
  have hG : ∀ q, (InRange (c.F + 32#64) 16 q ∨ InRegions ob q) →
      ¬ memFoot c.ma s.hm s.x q ∧ ¬ TableMem s.tb q := by
    rintro q (hq | hq)
    · obtain ⟨-, -, -, h1, h2⟩ := h.stack_off hP (fbyte q hq)
      exact ⟨h1, h2⟩
    · exact obyte q hq
  have hfoot : ∀ q, memFoot c.ma s.hm s.x q ∨ TableMem s.tb q → m'.dmem.get? q = m.dmem.get? q := by
    intro q hq
    obtain ⟨ho, hmap⟩ := H.foot_ok' hla hq
    refine hfr.get_eq ho (fun hs ↦ ?_) (fun hg ↦ ?_) hmap
    · have := h.stack_off hP (hsub.1 q (scratchRet_of_scratch hs))
      rcases hq with hq | hq
      · exact this.2.2.2.1 hq
      · exact this.2.2.2.2 hq
    · rcases hq with hq | hq
      · exact (hG q hg).1 hq
      · exact (hG q hg).2 hq
  -- `ob`'s blocks are none of the `Mem`'s, of `mt`'s, of `TABLE`'s.
  have hobM : ∀ b ∈ s.hm.blocks s.x, b ∉ ob := fun b hb hbo ↦ by
    have h1 := (h.tmpLive b (hobT b hbo)).2.2 b (List.mem_cons_of_mem _ hb)
    have h2 := (h.tmpLive b (hobT b hbo)).2.1
    unfold Apart at h1; omega
  have hobt : ∀ b ∈ mt, b ∉ ob := fun b hb hbo ↦ by
    have h1 := (List.pairwise_append.mp h.tmpApart).2.2 b hbo b hb
    have h2 := (h.tmpLive b (hobT b hbo)).2.1
    unfold Apart at h1; omega
  have hobG : ∀ g, s.tb = some g → ∀ b ∈ g.blocks babyTable, b ∉ ob := fun g hg b hb hbo ↦ by
    have h1 := (h.tmpTable b (hobT b hbo)).2 g hg b hb
    have h2 := (h.tmpLive b (hobT b hbo)).2.1
    unfold Apart at h1; omega
  -- The new block apart from what was live, mapped and not of `ob`.
  have newApart : b' ∉ ob → ∀ (r : Region), 0 < r.2 → NoWrap r.1 r.2 →
      (∀ q, InRange r.1 r.2 q → ¬ s.σ.own q ∧ (m.dmem.get? q).isSome ∧ ¬ InRegions ob q) →
      Apart b'.1 b'.2 r.1 r.2 := fun hn r hr hnw hq ↦ by
    rcases hmv with h' | h'
    · exact absurd h' hn
    · exact apart_symm (moved_apart h' hpos hr hnw hq)
  -- Bytes of a block live before, not of `ob`.
  have lbyte : ∀ b ∈ s.σ.live, b ∉ ob → ∀ q, InRange b.1 b.2 q →
      ¬ s.σ.own q ∧ (m.dmem.get? q).isSome ∧ ¬ InRegions ob q := fun b hb hbo q hq ↦
    ⟨not_own_of_live hla hb hq, isSome_of_mapped' (hla.2.2 b hb).1 hq, fun ⟨o, ho, hqo⟩ ↦ by
      have hol := (h.tmpLive o (hobT o ho)).1
      have hne : o ≠ b := fun e ↦ hbo (e ▸ ho)
      have hap : Apart o.1 o.2 b.1 b.2 :=
        ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hla.2.1 hol hb hne
      exact not_inRange_of_apart' (hla.2.2 o hol).2.1 (hla.2.2 b hb).2.1 hap hqo hq⟩
  -- The `Mem`'s regions' bytes.
  have mbyte : ∀ r ∈ memRegions c.ma s.hm s.x, ∀ q, InRange r.1 r.2 q →
      ¬ s.σ.own q ∧ (m.dmem.get? q).isSome ∧ ¬ InRegions ob q := fun r hr q hq ↦
    ⟨(H.foot_ok' hla (.inl (.inl ⟨r, hr, hq⟩))).1, (H.foot_ok' hla (.inl (.inl ⟨r, hr, hq⟩))).2,
      fun ho ↦ (obyte q ho).1 (.inl ⟨r, hr, hq⟩)⟩
  have hrpos : ∀ r ∈ memRegions c.ma s.hm s.x, 0 < r.2 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · show 0 < memBytes; decide
    · exact H.pos r hr
  have b'nw : NoWrap b'.1 b'.2 := (hla'.2.2 b' ((hl' b').2 (.inl rfl))).2.1
  -- The step.
  have hs2 := BStep.of_moved (tb := s.tb) (B := s.hm.blocks s.x ++ (ob ++ mt))
    (B' := s.hm.blocks s.x ++ (b' :: mt)) (fun b hb ↦ (hB.live b hb).1) hrp hno hl'
    (fun o ho ↦ List.mem_append_right _ (hobT o ho)) hmv (fun b ↦ by
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (hb | rfl | hb)
        · exact .inl ⟨.inl hb, hobM b hb⟩
        · exact .inr rfl
        · exact .inl ⟨.inr (.inr hb), hobt b hb⟩
      · rintro (⟨hb | hb | hb, hbo⟩ | rfl)
        · exact .inl hb
        · exact absurd hb hbo
        · exact .inr (.inr hb)
        · exact .inr (.inl rfl))
  have hmtL : ∀ b ∈ mt, b ∈ σ'.live := fun b hb ↦
    (hl' b).2 (.inr ⟨(h.tmpLive b (List.mem_append_right _ hb)).1, hobt b hb⟩)
  have hML : ∀ b ∈ s.hm.blocks s.x, b ∈ σ'.live := fun b hb ↦
    (hl' b).2 (.inr ⟨(H.live b hb).1, hobM b hb⟩)
  have hGL : ∀ g, s.tb = some g → ∀ b ∈ g.blocks babyTable, b ∈ σ'.live := fun g hg b hb ↦
    (hl' b).2 (.inr ⟨H.tableLive g hg b hb, hobG g hg b hb⟩)
  -- The new block apart from `TABLE`'s blocks.
  have b'G : ∀ g, s.tb = some g → ∀ b ∈ g.blocks babyTable, Apart b'.1 b'.2 b.1 b.2 := by
    intro g hg b hb
    have ht := H.table
    rw [hg] at ht
    have hbpos := babyBlocksPos g ht.2.2.2.2.2.1.2.1 b hb
    by_cases hbo : b' ∈ ob
    · exact (h.tmpTable b' (hobT b' hbo)).2 g hg b hb
    · exact newApart hbo b hbpos (hla.2.2 b (H.tableLive g hg b hb)).2.1
        (lbyte b (H.tableLive g hg b hb) (hobG g hg b hb))
  have hh2 : BHeld σ' m'.dmem (s.hm.blocks s.x ++ (b' :: mt)) s.tb := by
    have hlive : ∀ b ∈ s.hm.blocks s.x ++ (b' :: mt), b ∈ σ'.live := fun b hb ↦ by
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact hML b hb
      · exact (hl' _).2 (.inl rfl)
      · exact hmtL b hb
    refine ⟨fun b hb ↦ ⟨hlive b hb, (hla'.2.2 b (hlive b hb)).1, (hla'.2.2 b (hlive b hb)).2.1⟩,
      fun b hb ↦ ?_, fun g hg b hb ↦ ?_⟩
    · simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact H.pos b hb
      · exact hpos
      · exact (h.tmpLive b (List.mem_append_right _ hb)).2.1
    · obtain ⟨h1, h2, h3⟩ := hB.table g hg b hb
      refine ⟨hGL g hg b hb, h2, fun hb' ↦ ?_⟩
      simp only [List.mem_append, List.mem_cons] at hb'
      rcases hb' with hb' | rfl | hb'
      · exact h3 (List.mem_append_left _ hb')
      · have := b'G g hg _ hb
        unfold Apart at this; omega
      · exact h3 (List.mem_append_right _ (List.mem_append_right _ hb'))
  have hstep := (BStep.trans hP.1.rt.2.2.1 hP.1.held.live h.step hB hs2 hh2
    fun q hq _ ↦ hP.stack0 hq).mono (W' := c.W) (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact hq
      · exact .inl (hsub.2 q hq)
      · exact .inl (hP.frame_scratch (o := 32) (by decide) hq)) (fun b ↦ Iff.rfl)
  -- The new block among `spread`'s own.
  have b'M : ∀ r ∈ memRegions c.ma s.hm s.x, Apart b'.1 b'.2 r.1 r.2 := fun r hr ↦ by
    by_cases hbo : b' ∈ ob
    · exact (h.tmpLive b' (hobT b' hbo)).2.2 r hr
    · exact newApart hbo r (hrpos r hr) (H.disj.1 r hr) (mbyte r hr)
  refine ⟨hstep, H.frame hfoot hML hGL (fun b hb hb0 q hq hqm ↦ ?_) hrp.2.2.2.2.1 hG,
    fun i hi ↦ (hfoot _ (.inl (.inl ⟨_, List.mem_cons_self, SegWalk.inRange_of_lt _ (by
      unfold memBytes; rcases hi with hi | hi | hi <;> omega)⟩))).trans (h.kept i hi),
    h.mask, fun b hb ↦ ?_, ?_, fun r hr ↦ ?_, hdf, h.g⟩
  · -- A new live block: `b'`, apart from the `Mem`.
    rcases (hl' b).1 hb with rfl | ⟨h1, -⟩
    · exact not_inRange_of_apart' b'nw (H.disj.1 _ List.mem_cons_self) (b'M _ List.mem_cons_self)
        hq hqm
    · exact hb0 h1
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨(hl' _).2 (.inl rfl), hpos, b'M⟩
    · obtain ⟨-, h2, h3⟩ := h.tmpLive b (List.mem_append_right _ hb)
      exact ⟨hmtL b hb, h2, h3⟩
  · refine List.Pairwise.cons (fun b hb ↦ ?_) (List.pairwise_append.mp h.tmpApart).2.1
    by_cases hbo : b' ∈ ob
    · exact (List.pairwise_append.mp h.tmpApart).2.2 b' hbo b hb
    · have hbt := List.mem_append_right ob hb
      exact newApart hbo b (h.tmpLive b hbt).2.1 (h.off_held hP (List.mem_append_right _ hbt)).2.1
        (lbyte b (h.tmpLive b hbt).1 (hobt b hb))
  · rcases List.mem_cons.mp hr with rfl | hr
    · by_cases hbo : r ∈ ob
      · exact h.tmpTable r (hobT r hbo)
      · have ht := H.table
        refine ⟨newApart hbo _ (by show 0 < tableBytes; decide) ht.2.1 fun q hq ↦
          ⟨ht.2.2.1 q ⟨_, List.mem_singleton_self _, hq⟩, isSome_of_mapped' ht.1 hq,
            fun ho ↦ (obyte q ho).2 (.inl hq)⟩, b'G⟩
    · exact h.tmpTable r (List.mem_append_right _ hr)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
