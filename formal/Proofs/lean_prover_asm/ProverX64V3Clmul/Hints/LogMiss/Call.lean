module

public import ProverX64V3Clmul.Hints.LogMiss.Keep
public import ProverX64V3Clmul.Hints.Dlog.Ends

/-!
# `GPow::log_miss`: what the run keeps across its own writes and its calls

- `Carry.init`: from the entry, the pushes and the return slot written.
- `Carry.write`: the function's own write of a call's return slot.
- `Carry.callFind`: the call of `GPow::find`, the first: the table unchanged, `bounded_dlog`'s
  table perhaps built.
- `Carry.callBlocks`: a callee (`GPow::extend`, `Index::insert`) given some of the `GPow`'s bytes
  and the blocks `O`, handing back the blocks `N` in their place.

Each callee is called with RSP at the frame's base `F`.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints

public section

/-! ## Blocks -/

/-- Two blocks of a disjoint list in two of its sublists: none, the blocks holding bytes. -/
theorem not_mem_both {P O : List Region} (hPO : ∀ a ∈ P, ∀ b ∈ O, Apart a.1 a.2 b.1 b.2)
    {b : Region} (hb : b ∈ P) (hb' : b ∈ O) (hpos : 0 < b.2) : False := by
  have := hPO b hb b hb'
  unfold Apart at this
  omega

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch InRange at h; unfold scratchRet InRange; omega

/-- **Blocks replaced in a disjoint list**: `N`, not wrapping, pairwise apart, each apart from the
others, in place of `O`. -/
theorem disjoint_replace {x y : Region} {P O N Q : List Region}
    (hd : Disjoint (x :: y :: (P ++ O ++ Q))) (hN : Disjoint N)
    (hF : ∀ b ∈ N, ∀ z ∈ x :: y :: (P ++ Q), Apart z.1 z.2 b.1 b.2) :
    Disjoint (x :: y :: (P ++ N ++ Q)) := by
  obtain ⟨hw, hp⟩ := hd
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons] at hp
  obtain ⟨hx, ⟨hy, ⟨⟨hP, -, -⟩, hQ, hPOQ⟩⟩⟩ := hp
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | rfl | (hb | hb) | hb
    · exact hw _ List.mem_cons_self
    · exact hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hw _ (by simp [hb])
    · exact hN.1 b hb
    · exact hw _ (by simp [hb])
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons]
  have hFx := fun b hb ↦ hF b hb x List.mem_cons_self
  have hFy := fun b hb ↦ hF b hb y (List.mem_cons_of_mem _ List.mem_cons_self)
  have hFP : ∀ b ∈ N, ∀ z ∈ P, Apart z.1 z.2 b.1 b.2 := fun b hb z hz ↦ hF b hb z (by simp [hz])
  have hFQ : ∀ b ∈ N, ∀ z ∈ Q, Apart z.1 z.2 b.1 b.2 := fun b hb z hz ↦ hF b hb z (by simp [hz])
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, ⟨hP, hN.2, fun b hb b' hb' ↦ hFP b' hb' b hb⟩, hQ,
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
    · exact (hFQ b hb b' hb').symm

/-- **The live blocks across two swaps.** -/
theorem LiveSwap.step {σ0 σ1 σ2 : RtState} {O C X Y C' : List Region} (h1 : LiveSwap σ0 σ1 O C)
    (h2 : LiveSwap σ1 σ2 X Y) (hC : ∀ b, b ∈ C' ↔ (b ∈ C ∧ b ∉ X) ∨ b ∈ Y)
    (hX : ∀ b ∈ σ0.live, b ∉ O → b ∉ X) : LiveSwap σ0 σ2 O C' := by
  intro b
  rw [h2 b, h1 b, hC b]
  constructor
  · rintro (⟨hb | hb, hx⟩ | hb)
    · exact .inl hb
    · exact .inr (.inl ⟨hb, hx⟩)
    · exact .inr (.inr hb)
  · rintro (hb | ⟨hb, hx⟩ | hb)
    · exact .inl ⟨.inl hb, hX b hb.1 hb.2⟩
    · exact .inl ⟨.inr hb, hx⟩
    · exact .inr hb

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- `HandedAll` at a later state that keeps the mapped bytes. -/
theorem HandedAll.kept {S : Nat} {σ σ' : RtState} {m m1 m2 : MachineData} {bs : List Region}
    (h : HandedAll S σ σ' m m1 bs) (hk : Kept m1.dmem m2.dmem) : HandedAll S σ σ' m m2 bs :=
  fun b hb ↦ ⟨fun i hi ↦ hk _ ((h b hb).1 i hi), (h b hb).2.1, (h b hb).2.2⟩

/-- `bounded_dlog`'s table built: its blocks hold bytes. -/
theorem table_pos {σ : RtState} {d : DataMem} {g : GPowHdr} (h : TableBuilt σ d g) {b : Region}
    (hb : b ∈ g.blocks babyTable) : 0 < b.2 :=
  h.1.blocks_pos DlogProof.babyTable_inv hb

end

/-! ## The table and the stack along the run -/

public section

variable [Kraken.Labels] {c : Call} {σ : RtState} {h : GPowHdr} {t : GPow} {tb : Option GPowHdr}
  {d : MachineData}

namespace Ctx

variable (C : Ctx c)
include C

/-- The frame's 48 bytes below the entry's RSP are on its stack. -/
theorem frame_stk {q : BitVec 64} (hq : InRange c.F 48 q) : scratchRet c.m0 c.N q ∧ scratch c.m0 c.N q := by
  have hT := C.T
  have hF := C.F_toNat
  have htop := C.top
  simp only [Call.N, extendFrame, logMissFrame] at hT
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF]; omega), hF] at hq
  rw [C.stk_iff, scratch_iff C.T]
  simp only [Call.N, extendFrame, logMissFrame]
  omega

/-- The pushes and the return address: on the entry's stack, from `F + 8`. -/
theorem push_stk {q : BitVec 64} (hq : c.F.toNat + 8 ≤ q.toNat) (hq' : q.toNat < (rspOf c.m0).toNat + 8) :
    scratchRet c.m0 c.N q := by
  have hT := C.T
  have hF := C.F_toNat
  simp only [Call.N, extendFrame, logMissFrame] at hT
  rw [C.stk_iff]
  simp only [Call.N, extendFrame, logMissFrame]
  omega

end Ctx

namespace Carry

/-- **A byte of `bounded_dlog`'s table**: not the runtime's, mapped, none of the `GPow`'s nor of
its blocks, off the entry's stack. -/
theorem tab_solid (C : Ctx c) (cr : Carry c σ h t tb d) {q : BitVec 64} (hq : TableMem tb q) :
    ¬ σ.own q ∧ (d.dmem.get? q).isSome ∧ ¬ InRange c.a gpowBytes q ∧ ¬ InRegions (h.blocks t) q ∧
      ¬ scratchRet c.m0 c.N q := by
  have hr : ∀ r ∈ (c.a, gpowBytes) :: h.blocks t, NoWrap r.1 r.2 :=
    fun r hr ↦ cr.disj.1 r (List.mem_cons_of_mem _ hr)
  rcases hq with hq | ⟨g, hg, b, hb, hq⟩
  · obtain ⟨hmap, hnw, hown, -⟩ := cr.tab
    obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    refine ⟨hown _ ⟨_, List.mem_singleton_self _, hq⟩, hmap i hi, fun h' ↦ ?_, fun ⟨r, hr', h'⟩ ↦ ?_,
      fun h' ↦ not_in_of_apart C.toff hnw C.stk_noWrap h' hq⟩
    · exact not_in_of_apart (cr.offt _ List.mem_cons_self).1 C.a_noWrap hnw hq h'
    · exact not_in_of_apart (cr.offt r (List.mem_cons_of_mem _ hr')).1
        (hr r (List.mem_cons_of_mem _ hr')) hnw hq h'
  · have hbt := DlogTableAt.built cr.tab hg
    obtain ⟨hbl, hbm, hbw⟩ := hbt.2.2.1 b hb
    obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    refine ⟨cr.fr.2.2.1.1 b hbl i hi, hbm i hi, fun h' ↦ ?_, fun ⟨r, hr', h'⟩ ↦ ?_,
      fun h' ↦ not_in_of_apart (cr.tbstk g hg b hb) hbw C.stk_noWrap h' hq⟩
    · exact not_in_of_apart ((cr.offt _ List.mem_cons_self).2 g hg b hb) C.a_noWrap hbw hq h'
    · exact not_in_of_apart ((cr.offt r (List.mem_cons_of_mem _ hr')).2 g hg b hb)
        (hr r (List.mem_cons_of_mem _ hr')) hbw hq h'

/-- A byte of the `GPow` or of its blocks: not the runtime's, mapped, off the entry's stack. -/
theorem obj_solid (C : Ctx c) (cr : Carry c σ h t tb d) {q : BitVec 64}
    (hq : InRange c.a gpowBytes q ∨ InRegions (h.blocks t) q) :
    ¬ σ.own q ∧ (d.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 c.N q := by
  rcases hq with hq | ⟨b, hb, hq⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact ⟨cr.own _ ⟨_, List.mem_singleton_self _, hq⟩, cr.a_mapped C i hi,
      fun h' ↦ not_in_of_apart (List.rel_of_pairwise_cons cr.disj.2 List.mem_cons_self)
        C.stk_noWrap C.a_noWrap hq h'⟩
  · obtain ⟨hbl, hbm, hbw⟩ := cr.live b hb
    obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact ⟨cr.fr.2.2.1.1 b hbl i hi, hbm i hi, fun h' ↦ not_in_of_apart
      (List.rel_of_pairwise_cons cr.disj.2 (List.mem_cons_of_mem _ hb)) C.stk_noWrap hbw hq h'⟩

/-- A block of the `GPow`'s is fresh. -/
theorem blk_fresh (cr : Carry c σ h t tb d) {q : BitVec 64} (hq : InRegions (h.blocks t) q) :
    FreshB c q := by
  obtain ⟨b, hb, hq⟩ := hq
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact cr.fresh b hb i hi

/-- A byte now unmapped was the runtime's, unmapped or an old block's. -/
theorem none_at (cr : Carry c σ h t tb d) {q : BitVec 64} (hn : (d.dmem.get? q).isNone) : FreshB c q := by
  by_contra h
  unfold FreshB at h
  push Not at h
  have hm : (c.m0.dmem.get? q).isSome := by
    cases he : c.m0.dmem.get? q with
    | none => exact absurd (by rw [he]; rfl) h.2.1
    | some => rfl
  exact not_isNone_of_isSome (cr.kept q (fun h' ↦ h'.elim h.1 h.2.2) hm) hn

/-- **A byte the run may release nothing of** — data memory at the entry, neither the runtime's nor an old block's — is
now neither the runtime's nor a block's. -/
theorem solid (C : Ctx c) (cr : Carry c σ h t tb d) {q : BitVec 64}
    (h0 : ¬ (c.σ0.own q ∨ InRegions c.old q)) (hm : (c.m0.dmem.get? q).isSome) :
    ¬ σ.own q ∧ ¬ InRegions (h.blocks t) q := by
  have hf : ¬ FreshB c q := fun h ↦ h.elim (fun h ↦ h0 (.inl h)) fun h ↦
    h.elim (not_isNone_of_isSome hm) fun h ↦ h0 (.inr h)
  refine ⟨fun ho ↦ ?_, fun hb ↦ hf (cr.blk_fresh hb)⟩
  rcases cr.own_gg ho with h | h | h | h | h
  · exact h0 (.inl h)
  · exact not_isNone_of_isSome hm h
  · exact cr.own _ ⟨_, List.mem_singleton_self _, h⟩ ho
  · exact hf h
  · exact (cr.tab_solid C h).1 ho

/-- **A callee's memory, from the frame's base**: the pushes and the return address as they were,
the callee giving nothing on the entry's stack. -/
theorem pushed_call (C : Ctx c) (cr : Carry c σ h t tb d) (hr : rspOf d = c.F) {σ' : RtState}
    {d' : MachineData} {G Rel : BitVec 64 → Prop} (hpost : RtPostRel c.rt c.n σ σ' G Rel d d')
    (hG : ∀ q, G q → ¬ scratchRet c.m0 c.N q) : Pushed c d'.dmem := by
  have hT := C.T
  have hF := C.F_toNat
  have htop := C.top
  simp only [Call.N, extendFrame, logMissFrame] at hT
  have hag : ∀ q, c.F.toNat + 8 ≤ q.toNat → q.toNat < (rspOf c.m0).toNat + 8 →
      d'.dmem.get? q = d.dmem.get? q := fun q h1 h2 ↦ by
    have hs := C.push_stk h1 h2
    obtain ⟨-, ho, hm⟩ := cr.stk C hs
    refine hpost.2.2.2.1 q fun h' ↦ ?_
    rcases h' with h' | h' | h' | h'
    · exact ho h'
    · rw [scratch_iff (by rw [hr, hF]; simp only [Call.n, extendFrame]; omega), hr, hF] at h'
      omega
    · exact hG q h' hs
    · exact not_isNone_of_isSome hm h'
  have hw : ∀ o v, 16 ≤ o → o + 8 ≤ 48 → WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 hw ↦
    hw.of_agree fun i hi ↦ hag _
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [hF]; omega), hF]; omega),
        toNat_add_of_lt (by rw [hF]; omega), hF]; omega)
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [hF]; omega), hF]; omega),
        toNat_add_of_lt (by rw [hF]; omega), hF]; omega)
  exact ⟨hw 16 _ (by decide) (by decide) cr.pu.rbx, hw 24 _ (by decide) (by decide) cr.pu.r14,
    hw 32 _ (by decide) (by decide) cr.pu.r15, hw 40 _ (by decide) (by decide) cr.pu.rbp,
    fun j hj ↦ by
      show d'.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) = _
      rw [hag _ (by rw [toNat_add_of_lt (by omega)]; omega) (by rw [toNat_add_of_lt (by omega)]; omega)]
      exact cr.pu.ret j hj⟩

/-- **The function's own writes**, in its frame below the pushes' end: the run keeps what it kept. -/
theorem frameWrite (C : Ctx c) (cr : Carry c σ h t tb d) {d' : MachineData} {W : BitVec 64 → Prop}
    (hk : Kept d.dmem d'.dmem) (hso : SameOutside d.dmem d'.dmem W) (hW : ∀ q, W q → InRange c.F 48 q)
    (hpu : Pushed c d'.dmem) : Carry c σ h t tb d' := by
  have hag : ∀ q, ¬ scratchRet c.m0 c.N q → d'.dmem.get? q = d.dmem.get? q :=
    fun q hq ↦ hso q fun h' ↦ hq (C.frame_stk (hW q h')).1
  refine
    { fr := (KeccakGkr.Frame.ext cr.fr hk hso
        (fun q hq ↦ (cr.stk C (C.frame_stk (hW q hq)).1).2.1)
        (fun l hl i hi hq ↦ C.rtpre.2.2.2.2.2 l hl i hi (C.frame_stk (hW _ hq)).1)).mono
        (fun q hq ↦ hq.elim id fun hq ↦ (C.frame_stk (hW q hq)).2) fun _ h ↦ h
      kept := fun p hp hm ↦ hk p (cr.kept p hp hm)
      pu := hpu
      gp := GPowAt.of_agree cr.gp fun q hq ↦ hag q (cr.obj_solid C hq).2.2
      inv := cr.inv
      live := fun b hb ↦ ⟨(cr.live b hb).1, fun i hi ↦ hk _ ((cr.live b hb).2.1 i hi), (cr.live b hb).2.2⟩
      disj := cr.disj
      own := cr.own
      swap := cr.swap
      fresh := cr.fresh
      coff := cr.coff
      tab := DlogTableAt.of_agree cr.tab fun q hq ↦ hag q (cr.tab_solid C hq).2.2.2.2
      step := cr.step
      hand := HandedAll.kept cr.hand hk
      offt := cr.offt
      tbstk := cr.tbstk
      hole := cr.hole.trans (HoleKept.of_sameOutside hso fun q hq ↦
        (cr.stk C (C.frame_stk (hW q hq)).1).2.2) }

/-- **A call's return slot written**: the run keeps what it kept. -/
theorem write (C : Ctx c) (cr : Carry c σ h t tb d) {d' : MachineData} (hk : Kept d.dmem d'.dmem)
    (hso : SameOutside d.dmem d'.dmem (InRange c.F 8)) : Carry c σ h t tb d' := by
  have hT := C.T
  have hF := C.F_toNat
  have htop := C.top
  simp only [Call.N, extendFrame, logMissFrame] at hT
  have hag : ∀ q, c.F.toNat + 8 ≤ q.toNat → q.toNat < (rspOf c.m0).toNat + 8 →
      d'.dmem.get? q = d.dmem.get? q := fun q h1 h2 ↦ hso q fun h' ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF]; omega)] at h'
    omega
  have hw : ∀ o v, 16 ≤ o → o + 8 ≤ 48 → WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 hw ↦
    hw.of_agree fun i hi ↦ hag _
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [hF]; omega), hF]; omega),
        toNat_add_of_lt (by rw [hF]; omega), hF]; omega)
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [hF]; omega), hF]; omega),
        toNat_add_of_lt (by rw [hF]; omega), hF]; omega)
  refine cr.frameWrite C hk hso (fun q hq ↦ ?_) ⟨hw 16 _ (by decide) (by decide) cr.pu.rbx,
    hw 24 _ (by decide) (by decide) cr.pu.r14, hw 32 _ (by decide) (by decide) cr.pu.r15,
    hw 40 _ (by decide) (by decide) cr.pu.rbp, fun j hj ↦ ?_⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF]; omega), hF] at hq ⊢
    omega
  · show d'.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) = _
    rw [hag _ (by rw [toNat_add_of_lt (by omega)]; omega) (by rw [toNat_add_of_lt (by omega)]; omega)]
    exact cr.pu.ret j hj

end Carry

/-- **The run from the entry**, its pushes and a call's return slot written in the frame. -/
theorem Carry.init (C : Ctx c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem)
    (hso : SameOutside c.m0.dmem d.dmem (InRange c.F 48)) (hpu : Pushed c d.dmem) :
    Carry c c.σ0 c.h0 c.t0 c.tb0 d := by
  have hag : ∀ q, ¬ scratchRet c.m0 c.N q → d.dmem.get? q = c.m0.dmem.get? q :=
    fun q hq ↦ hso q fun h' ↦ hq (C.frame_stk h').1
  refine
    { fr := (Frame.of_writes C.rtpre hk hso fun q hq ↦ (C.frame_stk hq).1).mono
        (fun q hq ↦ (C.frame_stk hq).2) fun _ h ↦ h.elim
      kept := fun p _ hm ↦ hk p hm
      pu := hpu
      gp := GPowAt.of_agree C.gp0 fun q hq ↦ hag q fun hs ↦ by
        obtain ⟨-, -, h1, h2⟩ := C.stk hs
        exact hq.elim h1 h2
      inv := C.inv0
      live := fun b hb ↦ ⟨(C.heap.1 b hb).1, fun i hi ↦ hk _ ((C.heap.1 b hb).2.1 i hi),
        (C.heap.1 b hb).2.2⟩
      disj := C.disj0
      own := C.heap.2.2.2.1
      swap := fun b ↦ by
        rw [tableNew_self, List.append_nil]
        constructor
        · intro hb
          by_cases ho : b ∈ c.old
          · exact .inr ho
          · exact .inl ⟨hb, ho⟩
        · rintro (⟨hb, -⟩ | hb)
          · exact hb
          · exact (C.heap.1 b hb).1
      fresh := fun b hb j hj ↦ .inr (.inr ⟨b, hb, inRange_off0 hj⟩)
      coff := fun r hr ↦ C.coff0 r (List.mem_cons_of_mem _ hr)
      tab := DlogTableAt.of_agree C.tab fun q hq ↦ hag q fun hs ↦ by
        rcases hq with hq | ⟨g, hg, b, hb, hq⟩
        · exact not_in_of_apart C.toff C.tab.2.1 C.stk_noWrap hs hq
        · exact not_in_of_apart (C.tbstk g hg b hb) ((DlogTableAt.built C.tab hg).2.2.1 b hb).2.2
            C.stk_noWrap hs hq
      step := fun _ ↦ rfl
      hand := by rw [tableNew_self]; exact fun b hb ↦ absurd hb List.not_mem_nil
      offt := C.offt
      tbstk := C.tbstk
      hole := holeKept_of_writes C.rtpre hso fun q hq ↦ (C.frame_stk hq).1 }

/-- What the run gave the runtime grows with `bounded_dlog`'s table. -/
theorem Gg_mono {tb tb' : Option GPowHdr} (h : TableStep tb tb') {q : BitVec 64} (hq : Gg c tb q) :
    Gg c tb' q :=
  hq.imp_right fun hq ↦ hq.imp_right (TableMem.mono h)

omit [Kraken.Labels] in
/-- A block the table gained is one of its blocks now. -/
theorem mem_tableNew {tb0 tb : Option GPowHdr} {b : Region} (hb : b ∈ tableNew tb0 tb) :
    ∃ g, tb = some g ∧ b ∈ g.blocks babyTable := by
  cases tb0 <;> cases tb <;> simp_all [tableNew]

/-- `bounded_dlog`'s table with the runtime in `σ'`: `TABLE` not its, the blocks still live. -/
theorem DlogTableAt.swapσ {σ σ' : RtState} {d' : DataMem} (h : DlogTableAt σ d' tb)
    (hown : NotOwned σ' [(addrOf tableLabel, tableBytes)])
    (hlive : ∀ g, tb = some g → ∀ b ∈ g.blocks babyTable, b ∈ σ'.live) : DlogTableAt σ' d' tb := by
  obtain ⟨hm, hnw, -, hgot, hw⟩ := h
  refine ⟨hm, hnw, hown, hgot, ?_⟩
  cases tb with
  | none => exact hw
  | some g =>
    obtain ⟨hw0, hg, hgi, hbl, hdj, hco⟩ := hw
    exact ⟨hw0, hg, hgi, fun b hb ↦ ⟨hlive g rfl b hb, (hbl b hb).2⟩, hdj, hco⟩

namespace Carry

/-- **The call of `GPow::find`**, the run's first, from the frame's base: the table unchanged,
`bounded_dlog`'s table perhaps built. -/
theorem callFind (C : Ctx c) (cr : Carry c c.σ0 c.h0 c.t0 c.tb0 d) (hr : rspOf d = c.F)
    {σ' : RtState} {d' : MachineData} {tb' : Option GPowHdr}
    (hpost : RtPostRel c.rt c.n c.σ0 σ'
      (fun p ↦ InRange c.a gpowBytes p ∨ InRegions c.old p ∨ TableMem tb' p) (InRegions c.old) d d')
    (hown : NotOwned σ' [(c.a, gpowBytes)]) (hgp : GPowAt d'.dmem c.a c.h0 c.t0)
    (hswap : LiveSwap c.σ0 σ' c.old (c.old ++ tableNew c.tb0 tb'))
    (hhand : HandedAll c.n c.σ0 σ' d d' (tableNew c.tb0 tb'))
    (htab : DlogTableAt σ' d'.dmem tb') (hstep : TableStep c.tb0 tb')
    (hofft : OffTable tb' ((c.a, gpowBytes) :: c.old)) (hhk : HoleKept d d') :
    Carry c σ' c.h0 c.t0 tb' d' := by
  -- A byte of a block the table gained was the runtime's or unmapped.
  have hnew : ∀ g, tb' = some g → ∀ b ∈ g.blocks babyTable, c.tb0 = some g ∨
      ∀ i < b.2, c.σ0.own (b.1 + BitVec.ofNat 64 i) ∨
        (d.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := by
    intro g hg b hb
    cases h0 : c.tb0 with
    | some g0 =>
      rw [h0] at hstep
      exact .inl ((hstep rfl).symm.trans hg)
    | none =>
      refine .inr fun i hi ↦ ?_
      have hb' : b ∈ tableNew c.tb0 tb' := by rw [h0, hg]; exact hb
      rcases ((hhand b hb').2.2 i hi).1 with h' | h' | h'
      · exact .inl h'
      · exact .inr h'
      · exact h'.elim
  -- The new blocks' bytes: none of the stack's, of the `GPow`'s or of its blocks'.
  have hfreshT : ∀ g, tb' = some g → c.tb0 ≠ some g → ∀ b ∈ g.blocks babyTable, ∀ i < b.2,
      ¬ scratchRet c.m0 c.N (b.1 + BitVec.ofNat 64 i) ∧
        ¬ (InRange c.a gpowBytes (b.1 + BitVec.ofNat 64 i) ∨
          InRegions c.old (b.1 + BitVec.ofNat 64 i)) := by
    intro g hg hne b hb i hi
    have hp := ((hnew g hg b hb).resolve_left hne) i hi
    refine ⟨fun hs ↦ ?_, fun ho ↦ ?_⟩
    · obtain ⟨-, ho', hm⟩ := cr.stk C hs
      rcases hp with h' | h'
      · exact ho' h'
      · exact not_isNone_of_isSome hm h'
    · obtain ⟨ho', hm, -⟩ := cr.obj_solid C ho
      rcases hp with h' | h'
      · exact ho' h'
      · exact not_isNone_of_isSome hm h'
  have hG : ∀ q, (InRange c.a gpowBytes q ∨ InRegions c.old q ∨ TableMem tb' q) →
      ¬ scratchRet c.m0 c.N q := by
    rintro q (h' | h' | h' | ⟨g, hg, b, hb, h'⟩) hs
    · exact (C.stk hs).2.2.1 h'
    · exact (C.stk hs).2.2.2 h'
    · exact not_in_of_apart C.toff htab.2.1 C.stk_noWrap hs h'
    · by_cases hne : c.tb0 = some g
      · exact (cr.tab_solid C (q := q) (.inr ⟨g, hne, b, hb, h'⟩)).2.2.2.2 hs
      · obtain ⟨i, hi, rfl⟩ := inRange_elim h'
        exact (hfreshT g hg hne b hb i hi).1 hs
  refine
    { fr := (cr.fr.trans (Frame.of_postRel hpost fun _ h ↦ .inr (.inl h))).mono
        (fun q hq ↦ hq.elim id fun hq ↦ ?_) fun q hq ↦ ?_
      kept := fun p hp hm ↦ hpost.1.2 p hp (cr.kept p hp hm)
      pu := cr.pushed_call C hr hpost hG
      gp := hgp
      inv := cr.inv
      live := fun b hb ↦ ⟨(hswap b).2 (.inr (List.mem_append_left _ hb)),
        (hpost.2.2.1.2.2 b ((hswap b).2 (.inr (List.mem_append_left _ hb)))).1, (cr.live b hb).2.2⟩
      disj := cr.disj
      own := hown
      swap := hswap
      fresh := cr.fresh
      coff := cr.coff
      tab := htab
      step := hstep
      hand := fun b hb ↦ ⟨(hhand b hb).1, (hhand b hb).2.1, fun i hi ↦ ?_⟩
      offt := hofft
      tbstk := fun g hg b hb ↦ ?_
      hole := cr.hole.trans hhk }
  · exact (scratch_iff C.T).mpr (by
      have := C.in_stk hr (scratchRet_of_scratch hq)
      rw [C.stk_iff] at this
      have hT := C.T
      have hF := C.F_toNat
      rw [scratch_iff (by rw [hr, hF]; simp only [Call.n, Call.N, extendFrame, logMissFrame] at hT ⊢; omega),
        hr, hF] at hq
      simp only [Call.n, Call.N, extendFrame, logMissFrame] at hq ⊢
      omega)
  · rcases hq with hq | hq | hq | hq
    · exact Gg_mono hstep hq
    · exact .inl hq
    · exact .inr (.inl (.inr (.inr hq)))
    · exact .inr (.inr hq)
  · obtain ⟨h1, h2, h3⟩ := (hhand b hb).2.2 i hi
    refine ⟨?_, h2, fun hs ↦ ?_⟩
    · rcases h1 with h' | h' | h'
      · exact .inl h'
      · rcases cr.none_at h' with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact absurd h' (not_isNone_of_isSome (cr.obj_solid C (.inr h)).2.1)
      · exact h'.elim
    · obtain ⟨-, ho, hm⟩ := cr.stk C hs
      rcases h1 with h' | h' | h'
      · exact ho h'
      · exact not_isNone_of_isSome hm h'
      · exact h'
  · by_cases hne : c.tb0 = some g
    · exact cr.tbstk g hne b hb
    · have hbnw := ((DlogTableAt.built htab hg).2.2.1 b hb).2.2
      exact (apart_of_pred (by simp only [Call.N, extendFrame, logMissFrame]; omega)
        ((DlogTableAt.built htab hg).blocks_pos hb) C.stk_noWrap
        (P := fun q ↦ c.σ0.own q ∨ (d.dmem.get? q).isNone)
        (fun i hi hq ↦ by
          obtain ⟨-, ho, hm⟩ := cr.stk C (inRange_off0 hi)
          rcases hq with h' | h'
          · exact ho h'
          · exact not_isNone_of_isSome hm h')
        ((hnew g hg b hb).resolve_left hne)).symm

/-- **A callee that replaces the blocks `O` by `N`**, from the frame's base, given some of the
`GPow`'s bytes and `O`: the run keeps what it kept, with the new table. -/
theorem callBlocks (C : Ctx c) (cr : Carry c σ h t tb d) (hr : rspOf d = c.F) {σ' : RtState}
    {d' : MachineData} {h' : GPowHdr} {t' : GPow} {G : BitVec 64 → Prop} {P O N Q : List Region}
    (hpost : RtPostRel c.rt c.n σ σ' G (InRegions O) d d') (hGr : ∀ q, InRegions O q → G q)
    (hG : ∀ q, G q → InRange c.a gpowBytes q ∨ InRegions O q)
    (hown : NotOwned σ' [(c.a, gpowBytes)]) (hbl : h.blocks t = P ++ O ++ Q)
    (hbl' : h'.blocks t' = P ++ N ++ Q) (hgp : GPowAt d'.dmem c.a h' t') (hinv : t'.Inv)
    (hswap : LiveSwap σ σ' O N) (hmv : Moved c.n σ σ' d d' O N) (hNd : Disjoint N)
    (hcoffN : ConstsOff N) (hhk : HoleKept d d') : Carry c σ' h' t' tb d' := by
  have hO : ∀ b ∈ O, b ∈ h.blocks t := fun b hb ↦ by rw [hbl]; simp [hb]
  have hPQ : ∀ b, b ∈ P ∨ b ∈ Q → b ∈ h.blocks t := fun b hb ↦ by
    rw [hbl]; rcases hb with hb | hb <;> simp [hb]
  have hNmem : ∀ b ∈ N, b ∈ h'.blocks t' := fun b hb ↦ by rw [hbl']; simp [hb]
  have hpos : ∀ b ∈ h.blocks t, 0 < b.2 := fun b hb ↦ cr.gp.blocks_pos cr.inv hb
  have hpos' : ∀ b ∈ N, 0 < b.2 := fun b hb ↦ hgp.blocks_pos hinv (hNmem b hb)
  have hGobj : ∀ q, G q → InRange c.a gpowBytes q ∨ InRegions (h.blocks t) q := fun q hq ↦
    (hG q hq).imp_right fun ⟨b, hb, h1⟩ ↦ ⟨b, hO b hb, h1⟩
  -- The table's bytes: none given, not the runtime's after the call, unchanged.
  have hTG : ∀ q, TableMem tb q → ¬ G q := fun q hq hg ↦ by
    obtain ⟨-, -, h3, h4, -⟩ := cr.tab_solid C hq
    rcases hGobj q hg with h' | h'
    · exact h3 h'
    · exact h4 h'
  have hTO : ∀ q, TableMem tb q → ¬ InRegions O q := fun q hq ⟨b, hb, h1⟩ ↦
    (cr.tab_solid C hq).2.2.2.1 ⟨b, hO b hb, h1⟩
  have hTkeep : ∀ q, TableMem tb q → d'.dmem.get? q = d.dmem.get? q ∧ ¬ σ'.own q := by
    intro q hq
    obtain ⟨ho, hm, -, -, hs⟩ := cr.tab_solid C hq
    refine ⟨hpost.2.2.2.1 q fun h' ↦ ?_, fun h' ↦ ?_⟩
    · rcases h' with h' | h' | h' | h'
      · exact ho h'
      · exact hs (C.in_stk hr (scratchRet_of_scratch h'))
      · exact hTG q hq h'
      · exact not_isNone_of_isSome hm h'
    · rcases hpost.2.2.2.2.1 q h' with h' | h' | h'
      · exact ho h'
      · exact not_isNone_of_isSome hm h'
      · exact hTG q hq h'
  -- A block of the table built is none of `O`.
  have hTblk : ∀ g, tb = some g → ∀ b ∈ g.blocks babyTable, b ∉ O := fun g hg b hb hbO ↦
    hTO (b.1 + BitVec.ofNat 64 0) (.inr ⟨g, hg, b, hb, inRange_off0
      ((DlogTableAt.built cr.tab hg).blocks_pos hb)⟩) ⟨b, hbO, inRange_off0
      ((DlogTableAt.built cr.tab hg).blocks_pos hb)⟩
  -- The new blocks' bytes were the runtime's, unmapped, or `O`'s.
  have hNfresh : ∀ b ∈ N, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions O (b.1 + BitVec.ofNat 64 i) := by
    intro b hb i hi
    rcases hmv with he | hmv
    · subst he; exact .inr (.inr ⟨b, hb, inRange_off0 hi⟩)
    · exact ((hmv b hb).2.2 i hi).1
  -- A byte of the stack, the `GPow`, the other blocks or the table: none of the new blocks'.
  have hnotP : ∀ q, (¬ σ.own q ∧ (d.dmem.get? q).isSome ∧ ¬ InRegions O q) →
      ¬ (σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions O q) := by
    rintro q ⟨h1, h2, h3⟩ (h' | h' | h')
    · exact h1 h'
    · exact not_isNone_of_isSome h2 h'
    · exact h3 h'
  have hdisj := cr.disj
  rw [hbl] at hdisj
  have hdp := hdisj.2
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons] at hdp
  obtain ⟨hx, ⟨hy, ⟨⟨-, -, hPO⟩, -, hPOQ⟩⟩⟩ := hdp
  have hPO' : ∀ b ∈ P, b ∉ O := fun b hb hb' ↦ not_mem_both hPO hb hb' (hpos b (hO b hb'))
  have hQO : ∀ b ∈ Q, b ∉ O := fun b hb hb' ↦
    not_mem_both (fun a ha b hb ↦ (hPOQ a (.inr ha) b hb)) hb' hb (hpos b (hO b hb'))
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
      · exact (hPOQ b (.inr hb') z hz).symm
    have hnO : ¬ InRegions O (z.1 + BitVec.ofNat 64 i) := fun ⟨b, hb', hq⟩ ↦
      not_in_of_apart (hzO b hb') hzw (hdisj.1 b (by simp [hb'])) hq (inRange_off0 hi)
    simp only [List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | rfl | hz | hz
    · obtain ⟨-, ho, hm⟩ := cr.stk C (inRange_off0 hi)
      exact ⟨ho, hm, hnO⟩
    · obtain ⟨ho, hm, -⟩ := cr.obj_solid C (.inl (inRange_off0 hi))
      exact ⟨ho, hm, hnO⟩
    all_goals
      obtain ⟨ho, hm, -⟩ := cr.obj_solid C (.inr ⟨z, hPQ z (by tauto), inRange_off0 hi⟩)
      exact ⟨ho, hm, hnO⟩
  have hdisj' : Disjoint (stackRegion c.m0 c.N :: (c.a, gpowBytes) :: (P ++ N ++ Q)) :=
    disjoint_replace hdisj hNd fun b hb' z hz ↦
      apart_of_pred (P := fun q ↦ σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions O q)
        (by
          simp only [List.mem_cons, List.mem_append] at hz
          rcases hz with rfl | rfl | hz | hz
          · show 0 < c.N + 8; omega
          · show 0 < gpowBytes; decide
          all_goals exact hpos z (hPQ z (by tauto)))
        (hpos' b hb') (hdisj.1 z (by simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto))
        (fun i hi ↦ hnotP _ (hsolid z hz i hi)) (hNfresh b hb')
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
  have hlive' : ∀ b ∈ N, b ∈ σ'.live ∧ Mapped d'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := fun b hb ↦ by
    have hl := (hswap b).2 (.inr hb)
    obtain ⟨hm, hw, -⟩ := hpost.2.2.1.2.2 b hl
    exact ⟨hl, hm, hw⟩
  refine
    { fr := (cr.fr.trans (Frame.of_postRel hpost hGr)).mono
        (fun q hq ↦ hq.elim id fun hq ↦ ?_) fun q hq ↦ hq.elim id fun hq ↦ ?_
      kept := fun p hp hm ↦ hpost.1.2 p (fun h ↦ h.elim (cr.solid C hp hm).1 fun ⟨b, hb, h⟩ ↦
        (cr.solid C hp hm).2 ⟨b, hO b hb, h⟩) (cr.kept p hp hm)
      pu := cr.pushed_call C hr hpost fun q hq ↦ (cr.obj_solid C (hGobj q hq)).2.2
      gp := hgp
      inv := hinv
      live := fun b hb ↦ ?_
      disj := hbl' ▸ hdisj'
      own := hown
      swap := ?_
      fresh := fun b hb i hi ↦ ?_
      coff := fun r hr' ↦ ?_
      tab := ?_
      step := cr.step
      hand := fun b hb ↦ ⟨fun i hi ↦ by
          rw [(hTkeep _ (tableMem_of_new hb (inRange_off0 hi))).1]; exact (cr.hand b hb).1 i hi, (cr.hand b hb).2.1,
        fun i hi ↦ ?_⟩
      offt := fun r hr' ↦ ?_
      tbstk := cr.tbstk
      hole := cr.hole.trans hhk }
  · have hT := C.T
    have hF := C.F_toNat
    have := C.in_stk hr (scratchRet_of_scratch hq)
    rw [C.stk_iff] at this
    rw [scratch_iff (by rw [hr, hF]; simp only [Call.n, Call.N, extendFrame, logMissFrame] at hT ⊢; omega),
      hr, hF] at hq
    rw [scratch_iff C.T]
    simp only [Call.n, Call.N, extendFrame, logMissFrame] at hq this ⊢
    omega
  · rcases hGobj q hq with h' | h'
    · exact .inl h'
    · exact .inr (.inl (cr.blk_fresh h'))
  · rw [hbl'] at hb
    rcases (hmem' b).1 hb with ⟨hb1, hb2⟩ | hb1
    · rw [← hbl] at hb1
      obtain ⟨hl, hm, hw⟩ := cr.live b hb1
      have hl' := (hswap b).2 (.inl ⟨hl, hb2⟩)
      exact ⟨hl', (hpost.2.2.1.2.2 b hl').1, hw⟩
    · exact hlive' b hb1
  · rw [hbl', List.append_assoc (P ++ N), ← List.append_assoc]
    refine LiveSwap.step (C := P ++ O ++ Q ++ tableNew c.tb0 tb) (hbl ▸ cr.swap) hswap
      (fun b ↦ ?_) fun b hb0 hbo hbO ↦ ?_
    · simp only [List.mem_append]
      have := hmem' b
      simp only [List.mem_append] at this
      constructor
      · rintro (h1 | h1)
        · rcases this.1 h1 with ⟨h2, h3⟩ | h2
          · exact .inl ⟨.inl h2, h3⟩
          · exact .inr h2
        · obtain ⟨g, hg, hbg⟩ := mem_tableNew h1
          exact .inl ⟨.inr h1, hTblk g hg b hbg⟩
      · rintro (⟨h1 | h1, h2⟩ | h1)
        · exact .inl (this.2 (.inl ⟨h1, h2⟩))
        · exact .inr h1
        · exact .inl (this.2 (.inr h1))
    · have hp := hpos b (hO b hbO)
      rcases cr.fresh b (hO b hbO) 0 hp with h' | h' | ⟨b', hb', hq⟩
      · exact C.rtpre.2.2.1.1 b hb0 0 hp h'
      · exact not_isNone_of_isSome ((C.rtpre.2.2.1.2.2 b hb0).1 0 hp) h'
      · have hne : b ≠ b' := fun e ↦ hbo (e ▸ hb')
        exact not_in_of_apart (apart_of_live C.rtpre.2.2.1.2.1 hb0 (C.heap.1 b' hb').1 hne)
          (C.rtpre.2.2.1.2.2 b hb0).2.1 (C.heap.1 b' hb').2.2 hq (inRange_off0 hp)
  · rw [hbl'] at hb
    rcases (hmem' b).1 hb with ⟨hb1, -⟩ | hb1
    · exact cr.fresh b (hbl ▸ hb1) i hi
    · rcases hNfresh b hb1 i hi with h' | h' | ⟨b', hb'', hq⟩
      · rcases cr.own_gg h' with h'' | h'' | h''
        · exact .inl h''
        · exact .inr (.inl h'')
        · rcases h'' with h'' | h'' | h''
          · exact absurd h' (cr.own _ ⟨_, List.mem_singleton_self _, h''⟩)
          · exact h''
          · exact absurd h' (cr.tab_solid C h'').1
      · exact cr.none_at h'
      · obtain ⟨j, hj, he⟩ := inRange_elim hq
        rw [he]
        exact cr.fresh b' (hO b' hb'') j hj
  · rw [hbl'] at hr'
    simp only [List.mem_append] at hr'
    rcases hr' with (hr' | hr') | hr'
    · exact cr.coff r (hPQ r (.inl hr'))
    · exact hcoffN r hr'
    · exact cr.coff r (hPQ r (.inr hr'))
  · refine DlogTableAt.swapσ (DlogTableAt.of_agree cr.tab fun q hq ↦ (hTkeep q hq).1)
      (fun q hq ↦ (hTkeep q (.inl (by
        obtain ⟨r, hr', h'⟩ := hq
        rw [List.mem_singleton] at hr'; subst hr'; exact h'))).2) fun g hg b hb ↦ ?_
    exact (hswap b).2 (.inl ⟨((DlogTableAt.built cr.tab hg).2.2.1 b hb).1, hTblk g hg b hb⟩)
  · obtain ⟨h1, h2, h3⟩ := (cr.hand b hb).2.2 i hi
    obtain ⟨g, hg, hbg⟩ := mem_tableNew hb
    refine ⟨h1, (hTkeep _ (.inr ⟨g, hg, b, hbg, inRange_off0 hi⟩)).2, h3⟩
  · have hrnw : NoWrap r.1 r.2 := hdisj'.1 r (by rw [← hbl']; exact List.mem_cons_of_mem _ hr')
    rcases List.mem_cons.mp hr' with rfl | hr''
    · exact cr.offt _ List.mem_cons_self
    rw [hbl'] at hr''
    rcases (hmem' r).1 hr'' with ⟨hr1, -⟩ | hr1
    · exact cr.offt r (List.mem_cons_of_mem _ (hbl ▸ hr1))
    · -- A new block: its bytes were the runtime's, unmapped, or `O`'s; the table's none of these.
      have hT : ∀ q, TableMem tb q → ¬ (σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions O q) :=
        fun q hq ↦ hnotP q ⟨(cr.tab_solid C hq).1, (cr.tab_solid C hq).2.1, hTO q hq⟩
      refine ⟨(apart_of_pred (P := fun q ↦ σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions O q)
        (by decide) (hpos' r hr1) cr.tab.2.1 (fun i hi ↦ hT _ (.inl
        (inRange_off0 hi))) (hNfresh r hr1)).symm, fun g hg b hb ↦ ?_⟩
      exact (apart_of_pred (P := fun q ↦ σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions O q)
        ((DlogTableAt.built cr.tab hg).blocks_pos hb) (hpos' r hr1)
        ((DlogTableAt.built cr.tab hg).2.2.1 b hb).2.2
        (fun i hi ↦ hT _ (.inr ⟨g, hg, b, hb, inRange_off0 hi⟩)) (hNfresh r hr1)).symm

end Carry

end

end ProverX64V3Clmul.Hints.LogMissProof
