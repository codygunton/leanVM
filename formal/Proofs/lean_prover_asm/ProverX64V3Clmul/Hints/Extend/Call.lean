module

public import ProverX64V3Clmul.Hints.Extend.Store

/-!
# `GPow::extend`: a call that replaces some of the table's blocks

`Carry.call`: a callee called with RSP at the frame's base (`grow_one` on the strides, `insert` on
`coarse`), given some of the `GPow`'s bytes and the blocks `O` and handing back the blocks `N` in
their place (`Moved`, `LiveSwap`): the run keeps what it kept, with the new table.

`disjoint_replace`: blocks `N` whose bytes are none of the others' replace `O` in a disjoint list.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters

public section

/-- **Blocks replaced in a disjoint list**: `N`, not wrapping, pairwise apart, each apart from the
others, in place of `O`. -/
theorem disjoint_replace {x y : Region} {P O N Q : List Region}
    (hd : Disjoint (x :: y :: (P ++ O ++ Q))) (hN : ∀ b ∈ N, NoWrap b.1 b.2)
    (hNp : N.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hF : ∀ b ∈ N, ∀ z ∈ x :: y :: (P ++ Q), Apart z.1 z.2 b.1 b.2) :
    Disjoint (x :: y :: (P ++ N ++ Q)) := by
  obtain ⟨hw, hp⟩ := hd
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons] at hp
  obtain ⟨hx, ⟨hy, ⟨⟨hP, hO, hPO⟩, hQ, hPOQ⟩⟩⟩ := hp
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | rfl | (hb | hb) | hb
    · exact hw _ List.mem_cons_self
    · exact hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hw _ (by simp [hb])
    · exact hN b hb
    · exact hw _ (by simp [hb])
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons]
  have hFx := fun b hb ↦ hF b hb x List.mem_cons_self
  have hFy := fun b hb ↦ hF b hb y (List.mem_cons_of_mem _ List.mem_cons_self)
  have hFP : ∀ b ∈ N, ∀ z ∈ P, Apart z.1 z.2 b.1 b.2 := fun b hb z hz ↦ hF b hb z (by simp [hz])
  have hFQ : ∀ b ∈ N, ∀ z ∈ Q, Apart z.1 z.2 b.1 b.2 := fun b hb z hz ↦ hF b hb z (by simp [hz])
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, ⟨hP, hNp, fun b hb b' hb' ↦ (hFP b' hb' b hb)⟩, hQ,
    fun b hb b' hb' ↦ ?_⟩
  · rcases hb with rfl | (hb | hb) | hb
    · exact hx _ (.inl rfl)
    · exact hx _ (.inr (.inl (.inl hb)))
    · exact hFx b hb
    · exact hx _ (.inr (.inr hb))
  · rcases hb with (hb | hb) | hb
    · exact hy _ (.inl (.inl hb))
    · exact hFy b hb
    · exact hy _ (.inr hb)
  · rcases hb with hb | hb
    · exact hPOQ b (.inl hb) b' hb'
    · exact apart_symm (hFQ b hb b' hb')

/-- A block of a disjoint list in two of its sublists: none, the blocks being nonempty. -/
theorem not_mem_both {P O : List Region} (hPO : ∀ a ∈ P, ∀ b ∈ O, Apart a.1 a.2 b.1 b.2)
    {b : Region} (hb : b ∈ P) (hb' : b ∈ O) (hpos : 0 < b.2) : False := by
  have := hPO b hb b hb'
  unfold Apart at this
  omega

variable [Host] {c : Call}

namespace Carry

variable {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}

/-- **A call that replaces the blocks `O` by `N`**, from the frame's base: the run keeps what it
kept, with the new table. -/
theorem call (C : Ctx c) (cr : Carry c σ h t d) (hr : rspOf d = stackBelow c.m0 extendFrame)
    {σ' : RtState} {d' : MachineData} {h' : GPowHdr} {t' : GPow} {G Gr : BitVec 64 → Prop}
    {P O N Q : List Region} (hpost : RtPostRel c.rt c.S σ σ' G Gr d d')
    (hGr : ∀ q, Gr q → InRegions O q ∧ G q)
    (hG : ∀ q, G q → InRange c.a gpowBytes q ∨ InRegions O q)
    (hGown : ∀ q, G q → InRange c.a gpowBytes q → ¬ σ'.own q)
    (hbl : h.blocks t = P ++ O ++ Q) (hbl' : h'.blocks t' = P ++ N ++ Q)
    (hgp : GPowAt d'.dmem c.a h' t') (hinv : t'.Inv) (hlive : BlocksLive σ' d'.dmem N)
    (hswap : LiveSwap σ σ' O N) (hmv : Moved c.S σ σ' d d' O N)
    (hNp : N.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hhk : HoleKept d d') :
    Carry c σ' h' t' d' := by
  have hT := C.T
  have hN := C.N_ge
  have htop := C.top
  have hb := C.base_toNat
  have hS : c.N = c.S + 112 := rfl
  have hpos : ∀ b ∈ h.blocks t, 0 < b.2 := fun b hb ↦ blocks_pos cr.gp cr.inv hb
  have hpos' : ∀ b ∈ h'.blocks t', 0 < b.2 := fun b hb ↦ blocks_pos hgp hinv hb
  have hO : ∀ b ∈ O, b ∈ h.blocks t := fun b hb ↦ by rw [hbl]; simp [hb]
  have hdisj := cr.disj
  rw [hbl] at hdisj
  have hdp := hdisj.2
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons] at hdp
  obtain ⟨hx, ⟨hy, ⟨⟨-, -, hPO⟩, -, hPOQ⟩⟩⟩ := hdp
  have hPO' : ∀ b ∈ P, b ∉ O := fun b hb hb' ↦ not_mem_both hPO hb hb' (hpos b (hO b hb'))
  have hQO : ∀ b ∈ Q, b ∉ O := fun b hb hb' ↦
    not_mem_both (fun a ha b hb ↦ (hPOQ a (.inr ha) b hb)) hb' hb (hpos b (hO b hb'))
  -- The callee's stack is the function's.
  have hscr : ∀ q, scratch d c.S q → scratch c.m0 c.N q := fun q hq ↦ by
    rw [scratch_iff (by rw [hr, hb]; omega), hr, hb] at hq
    rw [scratch_iff hT]
    omega
  have hGg : ∀ q, G q → Gg c q := fun q hq ↦ (hG q hq).elim .inl fun ⟨b, hb', h1⟩ ↦
    cr.blk_gg ⟨b, hO b hb', h1⟩
  have hfr := (cr.fr.trans (Frame.of_postRel hpost fun q hq ↦ (hGr q hq).2)).mono
    (fun q hq ↦ hq.elim id fun hq ↦ .inl (hscr q hq)) fun q hq ↦ hq.elim id (hGg q)
  -- The function's stack from the frame's base up is the callee's caller's.
  have hstk : ∀ q, scratchRet c.m0 c.N q → (stackBelow c.m0 extendFrame).toNat ≤ q.toNat →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hq' ↦
    hpost.2.2.2.1 q fun h' ↦ by
      rcases h' with h' | h' | h' | h'
      · exact cr.stk_not_own C hq h'
      · rw [scratch_iff (by rw [hr, hb]; omega), hr] at h'
        omega
      · exact C.stk_not_gg hq (hGg q h')
      · exact not_isNone_of_isSome (cr.stk_mapped C hq) h'
  -- A byte of the function's stack, of the `GPow` or of the other blocks: not the runtime's,
  -- mapped, none of `O`'s.
  have hsolid : ∀ z ∈ stackRegion c.m0 c.N :: (c.a, gpowBytes) :: (P ++ Q), ∀ i < z.2,
      ¬ σ.own (z.1 + BitVec.ofNat 64 i) ∧ (d.dmem.get? (z.1 + BitVec.ofNat 64 i)).isSome ∧
        ¬ InRegions O (z.1 + BitVec.ofNat 64 i) := by
    intro z hz i hi
    have hzw : NoWrap z.1 z.2 := hdisj.1 z (by
      simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto)
    have hzO : ∀ b ∈ O, Apart z.1 z.2 b.1 b.2 := fun b hb' ↦ by
      simp only [List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | rfl | hz | hz
      · exact hx b (.inr (.inl (.inr hb')))
      · exact hy b (.inl (.inr hb'))
      · exact hPO z hz b hb'
      · exact apart_symm (hPOQ b (.inr hb') z hz)
    have hnO : ¬ InRegions O (z.1 + BitVec.ofNat 64 i) := fun ⟨b, hb', hq⟩ ↦
      not_inRange_of_apart hzw (hdisj.1 b (by simp [hb'])) (hzO b hb') (inRange_off0 hi) hq
    simp only [List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | rfl | hz | hz
    · exact ⟨cr.stk_not_own C (inRange_off0 hi), cr.stk_mapped C (inRange_off0 hi), hnO⟩
    · exact ⟨fun ho ↦ cr.own _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩ ho,
        cr.map i hi, hnO⟩
    all_goals
      have hzb : z ∈ h.blocks t := by rw [hbl]; simp [hz]
      exact ⟨cr.fr.2.2.1.1 z (cr.live z hzb).1 i hi, (cr.live z hzb).2.1 i hi, hnO⟩
  -- The new blocks' bytes were the runtime's, unmapped, or `O`'s.
  have hNfresh : ∀ b ∈ N, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions O (b.1 + BitVec.ofNat 64 i) :=
    fun b hb' i hi ↦ by
      rcases hmv with he | hmv
      · subst he; exact .inr (.inr ⟨b, hb', inRange_off0 hi⟩)
      · exact ((hmv b hb').2.2 i hi).1
  have hNmem : ∀ b ∈ N, b ∈ h'.blocks t' := fun b hb' ↦ by rw [hbl']; simp [hb']
  have hdisj' : Disjoint (stackRegion c.m0 c.N :: (c.a, gpowBytes) :: (P ++ N ++ Q)) :=
    disjoint_replace hdisj (fun b hb' ↦ (hlive b hb').2.2) hNp fun b hb' z hz ↦
      apart_of_pred (P := fun q ↦ σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions O q)
        (by
          simp only [List.mem_cons, List.mem_append] at hz
          rcases hz with rfl | rfl | hz | hz
          · show 0 < c.N + 8; omega
          · show 0 < gpowBytes; decide
          all_goals exact hpos z (by rw [hbl]; simp [hz]))
        (hpos' b (hNmem b hb')) (hdisj.1 z (by
          simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto))
        (fun i hi hq ↦ by
          obtain ⟨n1, n2, n3⟩ := hsolid z hz i hi
          rcases hq with hq | hq | hq
          · exact n1 hq
          · exact not_isNone_of_isSome n2 hq
          · exact n3 hq)
        (hNfresh b hb')
  have hmem' : ∀ b, b ∈ P ++ N ++ Q ↔ (b ∈ P ++ O ++ Q ∧ b ∉ O) ∨ b ∈ N := fun b ↦ by
    simp only [List.mem_append]
    constructor
    · rintro ((hb' | hb') | hb')
      · exact .inl ⟨.inl (.inl hb'), hPO' b hb'⟩
      · exact .inr hb'
      · exact .inl ⟨.inr hb', hQO b hb'⟩
    · rintro (⟨(hb' | hb') | hb', hn⟩ | hb')
      · exact .inl (.inl hb')
      · exact absurd hb' hn
      · exact .inr hb'
      · exact .inl (.inr hb')
  refine
    { hole := cr.hole.trans hhk
      fr := hfr
      saves := fun x hx' ↦ (cr.saves x hx').of_agree fun i hi ↦ by
        have hx'' : 64 ≤ x.1 ∧ x.1 + 8 ≤ 112 := by
          simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx'
          rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [add_off]
        refine hstk _ ?_ ?_
        · rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega
        · rw [toNat_add_of_lt (by omega)]; omega
      ret := fun j hj ↦ by
        rw [hstk _ (by rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega)
          (by rw [toNat_add_of_lt (by omega)]; omega)]
        exact cr.ret j hj
      gp := hgp
      inv := hinv
      live := fun b hb' ↦ by
        rw [hbl'] at hb'
        rcases (hmem' b).1 hb' with ⟨hb1, hb2⟩ | hb1
        · rw [← hbl] at hb1
          obtain ⟨hl, hm, hw⟩ := cr.live b hb1
          have hl' := (hswap b).2 (.inl ⟨hl, hb2⟩)
          exact ⟨hl', (hpost.2.2.1.2.2 b hl').1, hw⟩
        · exact hlive b hb1
      disj := hbl' ▸ hdisj'
      own := fun q ⟨r, hr', hq⟩ ho ↦ by
        rw [List.mem_singleton] at hr'
        subst hr'
        rcases hpost.2.2.2.2.1 q ho with h' | h' | h'
        · exact cr.own q ⟨_, List.mem_singleton_self _, hq⟩ h'
        · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
          exact not_isNone_of_isSome (cr.map i hi) h'
        · exact hGown q h' hq ho
      map := fun i hi ↦ by
        obtain ⟨n1, n2, n3⟩ := hsolid _ (List.mem_cons_of_mem _ List.mem_cons_self) i hi
        exact hpost.1.2 _ (fun h' ↦ h'.elim n1 fun h' ↦ n3 (hGr _ h').1) n2
      swap := by
        rw [hbl']
        refine LiveSwap.step (hbl ▸ cr.swap) hswap hmem' fun b hb0 hbo hbO ↦ ?_
        have hp := hpos b (hO b hbO)
        rcases cr.fresh b (hO b hbO) 0 hp with h' | h' | ⟨b', hb', hq⟩
        · exact C.rtpre.2.2.1.1 b hb0 0 hp h'
        · exact not_isNone_of_isSome ((C.rtpre.2.2.1.2.2 b hb0).1 0 hp) h'
        · have hne : b ≠ b' := fun e ↦ hbo (e ▸ hb')
          have hl' := (C.heap.1 b' hb').1
          exact not_inRange_of_apart (C.rtpre.2.2.1.2.2 b hb0).2.1 (C.heap.1 b' hb').2.2
            (apart_of_live C.rtpre.2.2.1.2.1 hb0 hl' hne) (inRange_off0 hp) hq
      fresh := fun b hb' i hi ↦ by
        rw [hbl'] at hb'
        rcases (hmem' b).1 hb' with ⟨hb1, -⟩ | hb1
        · exact cr.fresh b (hbl ▸ hb1) i hi
        · rcases hNfresh b hb1 i hi with h' | h' | ⟨b', hb'', hq⟩
          · rcases cr.own_gg h' with h'' | h''
            · exact absurd h' (cr.own _ ⟨_, List.mem_singleton_self _, h''⟩)
            · exact h''
          · rcases cr.fr.none_at h' with (h'' | h'' | h'') | h''
            · exact .inl h''
            · exact absurd h' (not_isNone_of_isSome (cr.map.isSome_of_inRange h''))
            · exact h''
            · exact .inr (.inl h'')
          · obtain ⟨j, hj, he⟩ := inRange_elim hq
            rw [he]
            exact cr.fresh b' (hO b' hb'') j hj }

end Carry

end

end ProverX64V3Clmul.Hints.ExtendProof
