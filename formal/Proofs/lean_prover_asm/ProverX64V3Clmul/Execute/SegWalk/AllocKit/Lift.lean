module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop

/-!
# `walk::<Segment>`'s hints: a piece's end lifted to the handler's entry

A handler runs pieces one after the other (`GetKit`'s observe, `GLog`'s `g_log_below`, the
allocation path at 4242), each stated over a context at its own entry: the handler's context `c`
with the machine stepped so far (`HCtx.at`). Its writes (`W_at`) are the handler's when RSP is
the loop's.

- `SegStep.fresh_entry`: a byte none of the runtime's, the segment's or `TABLE`'s at the entry is
  none of theirs after a step;
- `PieceCore.at`: a piece's core at the later context, the loop's locals given;
- `HandlerNext.of_step`: a piece's next hint, after a step from the handler's entry, is the
  handler's; `ErrOut.of_step`, its error exit, the error's blocks not empty.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {c : HCtx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {m1 : MachineData}

omit [Kraken.Labels] in
/-- **A later piece writes what the handler writes**, RSP the same. -/
theorem W_at (hr : rspOf m1 = rspOf c.m0) : (c.at σ1 h1 s1 tb1 m1).W = c.W := by
  funext p
  simp only [HCtx.W, HCtx.at, scratchRet, hr]

/-- **A byte none of the runtime's, the segment's or `TABLE`'s at the entry**, data memory there,
is none of theirs after a step that keeps the own ranges. -/
theorem SegStep.fresh_entry {S : Nat} {W : BitVec 64 → Prop}
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ1 h1 s1 tb1 c.m0 m1)
    (hown : s1.seg.own = c.s.seg.own) {p : BitVec 64} (hm : (c.m0.dmem.get? p).isSome)
    (ho : ¬ c.σ.own p) (hseg : ¬ SegW c.sa c.h c.s.seg c.pg c.n p) (htb : ¬ TableMem c.tb p) :
    ¬ σ1.own p ∧ ¬ SegW c.sa h1 s1.seg c.pg c.n p ∧ ¬ TableMem tb1 p := by
  -- A byte of a block the step handed out was the runtime's, unmapped or the old tables'.
  have hand : ∀ {G : BitVec 64 → Prop}, (∀ q, G q → InRegions c.h.blocks q) → ∀ {b : Region},
      Handed S c.σ σ1 G c.m0 m1 b.1 b.2 → InRange b.1 b.2 p → False := fun hG b hd hpb ↦ by
    rcases (handed_byte hd hpb).1 with h | h | h
    · exact ho h
    · exact absurd hm (by simpa using h)
    · exact hseg (segW_of_blocks (hG p h))
  refine ⟨hs.not_own_entry hm ho hseg, ?_, ?_⟩
  · rintro (h | ⟨b, hb, hpb⟩ | h)
    · exact hseg (.inl h)
    · rcases hs.handed b hb with h' | hd
      · exact hseg (.inr (.inl ⟨b, h', hpb⟩))
      · exact hand (fun _ h ↦ h) hd hpb
    · exact hseg (.inr (.inr (by unfold OwnCells segOwn at h ⊢; rw [← hown]; exact h)))
  · rintro (ht | ⟨x, hx, hin⟩)
    · exact htb (.inl ht)
    · cases htb' : c.tb with
      | some y =>
        rw [hs.table (by rw [htb']; rfl), htb'] at hx
        exact htb (.inr ⟨x, by rw [htb', hx], hin⟩)
      | none =>
        obtain ⟨b, hb, hpb⟩ := hin
        have hnew : b ∈ tableNew c.tb tb1 := by rw [htb', hx]; exact hb
        exact hand (fun _ h ↦ h) (hs.tableHanded b hnew) hpb

/-- **A piece's step after a step from the handler's entry** is one step from the entry, the
piece writing the handler's (`c.W`), RSP the same. -/
theorem SegStep.after (H : HFrame c)
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m1) (hr : rspOf m1 = c.R) (hown : s1.seg.own = c.s.seg.own) {W2 : BitVec 64 → Prop}
    (hW2 : ∀ p, W2 p → c.W p) {σ2 : RtState} {h2 : SegHdrs} {s2 : SegMem GPow}
    {tb2 : Option GPowHdr} {m2 : MachineData}
    (hs2 : SegStep c.rt (c.S + 8) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 W2 σ2 h2 s2 tb2 m1 m2) :
    SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ2 h2 s2 tb2 c.m0 m2 :=
  have hr0 : rspOf m1 = rspOf c.m0 := hr.trans H.rsp.symm
  (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs (hs2.mono hW2) hown
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rwa [hr0]) h2).mono
    fun p hp ↦ hp.elim id id

/-- **A piece's next hint is the handler's**: a step from the handler's entry to `m1` (RSP `R`,
the registers `kept` and the frame's bytes outside `fw` kept), then the piece from `m1` to its
next hint, writing in the frame only within `fw`. -/
theorem HandlerNext.of_step (H : HFrame c) {fw fw' : BitVec 64 → Prop} {kept : List Reg64}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m1)
    (hr : rspOf m1 = c.R) (hown : s1.seg.own = c.s.seg.own)
    (hsaved : ∀ r ∈ kept, reg m1 r = reg c.m0 r)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw p →
      m1.dmem.get? p = c.m0.dmem.get? p)
    (hfw : ∀ p, fw' p → fw p) {s' : SegMem GPow} {m : MachineData}
    (hN : HandlerNext (c.at σ1 h1 s1 tb1 m1) fw' kept s' m) : HandlerNext c fw kept s' m := by
  have hr0 : rspOf m1 = rspOf c.m0 := hr.trans H.rsp.symm
  obtain ⟨σ2, h2, tb2, hs2⟩ := hN.step
  rw [show (c.at σ1 h1 s1 tb1 m1).W = c.W from W_at hr0] at hs2
  refine
    { rsp := hN.rsp
      saved := fun r hr' ↦ (hN.saved r hr').trans (hsaved r hr')
      df := hN.df
      keep := fun p hp hf ↦ (hN.keep p hp fun h ↦ hf (hfw p h)).trans (hkeep p hp hf)
      step := ⟨σ2, h2, tb2, (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 hown
        fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rwa [hr0]) h2).mono
        fun p hp ↦ hp.elim id id⟩ }

/-- **A piece's error exit is the handler's**: a step from the handler's entry to `m1`, then the
piece from `m1` to an error exit, writing in the frame only within `fw`; the error's blocks not
empty (`hpos`, `ErrAt.pos`), so none is a block `TABLE` gained in the first step. -/
theorem ErrOut.of_step (H : HFrame c) {fw fw' : BitVec 64 → Prop} {kept : List Reg64}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m1)
    (hr : rspOf m1 = c.R) (hown : s1.seg.own = c.s.seg.own)
    (hsaved : ∀ r ∈ kept, reg m1 r = reg c.m0 r)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw p →
      m1.dmem.get? p = c.m0.dmem.get? p)
    (hfw : ∀ p, fw' p → fw p) {s' : SegMem GPow} {Res : List Region → MachineData → Prop}
    {m : MachineData} (hE : ErrOut (c.at σ1 h1 s1 tb1 m1) fw' kept s' Res m)
    (hpos : ∀ eb, Res eb m → ∀ b ∈ eb, 0 < b.2) : ErrOut c fw kept s' Res m := by
  have hr0 : rspOf m1 = rspOf c.m0 := hr.trans H.rsp.symm
  have hW : (c.at σ1 h1 s1 tb1 m1).W = c.W := W_at hr0
  obtain ⟨σ', h', tb', eb, hF2, hheld, hg, hts2, hlv, hhd, hth, hem, hfresh, hhk, hres⟩ := hE.err
  rw [show (c.at σ1 h1 s1 tb1 m1).rt = c.rt from rfl, hW] at hF2
  change ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ'
    (fun p ↦ SegW c.sa h1 s1.seg c.pg c.n p ∨ TableMem tb' p ∨ c.W p) (InRegions h1.blocks) m1 m
    at hF2
  change SegHeld σ' m.dmem c.sa h' s' c.pg c.pgt c.ga c.n c.gh tb' at hheld
  change s'.mem.g = s1.mem.g ∧ s'.seg.own = s1.seg.own at hg
  change TableStep tb1 tb' at hts2
  change LiveSwap σ1 σ' h1.blocks (h'.blocks ++ tableNew tb1 tb' ++ eb) at hlv
  change ∀ b ∈ h'.blocks ++ eb,
    b ∈ h1.blocks ∨ Handed (c.S + 8) σ1 σ' (InRegions h1.blocks) m1 m b.1 b.2 at hhd
  change ∀ b ∈ tableNew tb1 tb', Handed (c.S + 8) σ1 σ' (InRegions h1.blocks) m1 m b.1 b.2 at hth
  change ∀ e ∈ emptyCtrls h', e ∈ emptyCtrls h1 at hem
  change ∀ b ∈ eb, b ∉ h'.blocks ++ tableNew tb1 tb' at hfresh
  change HoleKept m1 m at hhk
  have hl := H.on.rt.2.2.1
  have hb := H.on.held.live
  -- A block `TABLE` gained in the first step is live at `m1`, apart from the tables `h1`: none of
  -- the error's, whose blocks the piece handed out of the runtime's, unmapped or `h1`'s bytes.
  have heb : ∀ b ∈ eb, b ∉ tableNew c.tb tb1 := fun b hbe hbt ↦ by
    have hpb := hpos eb hres b hbe
    have hl1 := hs.frame.2.2.1
    have hbl : b ∈ σ1.live := (hs.live b).2 (.inr (List.mem_append_right _ hbt))
    have h0 : InRange b.1 b.2 b.1 := by
      show (b.1 - b.1).toNat < b.2
      rw [BitVec.sub_self]; exact hpb
    obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
    have hoff : ∀ z ∈ h1.blocks, ¬ InRange z.1 z.2 b.1 := fun z hz hin ↦
      ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart'
        (hs.held.disj.1 z (mem_segRegions hz)) (hl1.2.2 b hbl).2.1
        ((hs.held.offTable z (mem_segRegions hz)).2 x hx b hbx) hin h0
    rcases hhd b (List.mem_append_right _ hbe) with hb1 | hd
    · exact hoff b hb1 h0
    · rcases (handed_byte hd h0).1 with h | h | ⟨z, hz, hin⟩
      · exact not_own_of_live hl1 hbl h0 h
      · have := (hl1.2.2 b hbl).1 0 hpb
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
        exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome this h
      · exact hoff z hz hin
  have hunm : ∀ p, (m1.dmem.get? p).isNone → c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.h.blocks p :=
    fun p hp ↦ (hs.frame.none_at hp).elim (·.imp_right .inr) (.inr ∘ .inl)
  have hts := tableStep_trans hs.table hts2
  have hfr : ∀ p, scratchRet c.m0 (c.S + 8) p → ¬ scratchRet m1 (c.S + 8) p →
      (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p ∧ ¬ InRegions c.h.blocks p :=
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rwa [hr0]) h2
  have hseg1 : ∀ p, SegW c.sa h1 s1.seg c.pg c.n p →
      SegW c.sa c.h c.s.seg c.pg c.n p ∨ c.σ.own p ∨ (c.m0.dmem.get? p).isNone := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact .inl (.inl hp)
    · rcases hs.src hp with h' | h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
      · exact .inl (segW_of_blocks h')
    · exact .inl (.inr (.inr (by unfold OwnCells segOwn at hp ⊢; rw [← hown]; exact hp)))
  have hsrc : ∀ p, σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions h1.blocks p →
      c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.h.blocks p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact hs.own hp
    · exact hunm p hp
    · exact hs.src hp
  refine
    { rsp := hE.rsp
      saved := fun r hr' ↦ (hE.saved r hr').trans (hsaved r hr')
      df := hE.df
      keep := fun p hp hf ↦ (hE.keep p hp fun h ↦ hf (hfw p h)).trans (hkeep p hp hf)
      err := ⟨σ', h', tb', eb, ⟨fun p hp hm ↦ ?_, hF2.2.1, hF2.2.2.1, ?_, ?_,
        hF2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.1.trans hs.frame.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.trans hs.frame.2.2.2.2.2.2.2⟩,
        hheld, ⟨hg.1.trans hs.g, hg.2.trans hown⟩, hts, ?_, ?_, ?_,
        fun e he ↦ hs.empty e (hem e he), ?_, hs.hole.trans hhk, hres⟩ }
  · -- what stays mapped
    refine hF2.1 p (fun h' ↦ ?_) (hs.frame.1 p hp hm)
    rcases h' with h' | h'
    · exact (hs.own h').elim (hp ∘ .inl) (·.elim (ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm) (hp ∘ .inr))
    · exact (hs.src h').elim (hp ∘ .inl) (·.elim (ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm) (hp ∘ .inr))
  · -- memory
    intro p hp
    have hp' : ¬ (c.σ.own p ∨ (SegW c.sa c.h c.s.seg c.pg c.n p ∨ TableMem tb' p ∨ c.W p) ∨
        InRegions c.h.blocks p ∨ (c.m0.dmem.get? p).isNone) := hp
    have hno : ¬ (c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.h.blocks p) := fun h' ↦ by
      rcases h' with h' | h' | h'
      · exact hp' (.inl h')
      · exact hp' (.inr (.inr (.inr h')))
      · exact hp' (.inr (.inr (.inl h')))
    rw [hF2.2.2.2.1 p fun h' ↦ ?_, hs.frame.2.2.2.1 p fun h' ↦ ?_]
    · rcases h' with h' | h' | h' | h'
      · exact hp' (.inl h')
      · rcases h' with h' | h' | h'
        · exact hp' (.inr (.inl (.inl h')))
        · exact hp' (.inr (.inl (.inr (.inl (tableMem_mono hts2 h')))))
        · exact hp' (.inr (.inl (.inr (.inr h'))))
      · exact hp' (.inr (.inr (.inl h')))
      · exact hp' (.inr (.inr (.inr h')))
    · rcases h' with h' | h' | h' | h'
      · exact hno (hs.own h')
      · rcases h' with h' | h' | h'
        · rcases hseg1 p h' with h' | h' | h'
          · exact hp' (.inr (.inl (.inl h')))
          · exact hp' (.inl h')
          · exact hp' (.inr (.inr (.inr h')))
        · exact hp' (.inr (.inl (.inr (.inl h'))))
        · exact hp' (.inr (.inl (.inr (.inr h'))))
      · exact hno (hs.src h')
      · exact hno (hunm p h')
  · -- the runtime's memory
    intro p hp
    exact hsrc p (hF2.2.2.2.2.1 p hp)
  · -- the live blocks
    intro b
    rw [hlv b, hs.live b]
    simp only [List.mem_append]
    constructor
    · rintro (⟨(⟨hbl, hbh⟩ | hb1 | hbt), hb1'⟩ | (hb2 | hbt) | hbe)
      · exact .inl ⟨hbl, hbh⟩
      · exact absurd hb1 hb1'
      · exact .inr (.inl (.inr ((tableNew_trans hs.table hts2).2 (.inl hbt))))
      · exact .inr (.inl (.inl hb2))
      · exact .inr (.inl (.inr ((tableNew_trans hs.table hts2).2 (.inr hbt))))
      · exact .inr (.inr hbe)
    · rintro (⟨hbl, hbh⟩ | (hb2 | hbt) | hbe)
      · by_cases hb1 : b ∈ h1.blocks
        · exact absurd (hs.not_new hl hb hbl hbh (hs.held.pos b hb1) hb1) id
        · exact .inl ⟨.inl ⟨hbl, hbh⟩, hb1⟩
      · exact .inr (.inl (.inl hb2))
      · rcases (tableNew_trans hs.table hts2).1 hbt with hbt | hbt
        · refine .inl ⟨.inr (.inr hbt), fun hb1 ↦ ?_⟩
          obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
          have hap := (hs.held.offTable b (mem_segRegions hb1)).2 x hx b hbx
          have := hs.held.pos b hb1
          unfold Apart at hap; omega
        · exact .inr (.inl (.inr hbt))
      · exact .inr (.inr hbe)
  · -- the new blocks and the error's
    intro b hb2
    rcases hhd b hb2 with hb1 | hd
    · rcases hs.handed b hb1 with hb0 | hd
      · exact .inl hb0
      · have hlive : b ∈ σ'.live := (hlv b).2 (by
          rcases List.mem_append.1 hb2 with h | h
          · exact .inr (List.mem_append_left _ (List.mem_append_left _ h))
          · exact .inr (List.mem_append_right _ h))
        exact .inr (handed_later hd (hF2.2.2.1.2.2 b hlive).1 fun p hp ↦ not_own_of_live hF2.2.2.1 hlive hp)
    · exact .inr (handed_earlier hd hs hfr)
  · -- `TABLE`'s new blocks
    intro b hbt
    rcases (tableNew_trans hs.table hts2).1 hbt with hbt1 | hbt2
    · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt1
      have hx2 : tb' = some x := hts2 (by rw [hx]; rfl) ▸ hx
      have hlive := SegHeld.table_live (hx2 ▸ hheld) hbx
      exact handed_later (hs.tableHanded b hbt1) (hF2.2.2.1.2.2 b hlive).1 fun p hp ↦
        not_own_of_live hF2.2.2.1 hlive hp
    · exact handed_earlier (hth b hbt2) hs hfr
  · -- the error's blocks are none of the machine's or `TABLE`'s new ones
    intro b hbe hbin
    rcases List.mem_append.1 hbin with h | h
    · exact hfresh b hbe (List.mem_append_left _ h)
    · rcases (tableNew_trans hs.table hts2).1 h with h | h
      · exact heb b hbe h
      · exact hfresh b hbe (List.mem_append_right _ h)

end

public section

variable [Host] {c : HCtx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {m1 : MachineData}

/-- **A piece's core at a later machine** `m1`: a step from the handler's entry (RSP `R`, the
direction flag clear, the own ranges kept), the loop's locals at `m1`. -/
theorem PieceCore.at (H : PieceCore c)
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m1) (hr : rspOf m1 = c.R) (hdf : m1.df = false) (hown : s1.seg.own = c.s.seg.own)
    (hloc : HintLocals m1.dmem c.R c.sa c.fp c.prog c.pc) :
    PieceCore (c.at σ1 h1 s1 tb1 m1) := by
  have hW : (c.at σ1 h1 s1 tb1 m1).W = c.W := W_at (hr.trans H.rsp.symm)
  obtain ⟨P, hP⟩ := H.sites
  have hkeep : ∀ p, P p → m1.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦ hP.step hP.w hs hp
  have hfr := fun p (hp : P p) ↦
    hs.fresh_entry hown (hP.mapped p hp) (hP.notOwned p hp) (hP.seg p hp) (hP.table p hp)
  -- A string's byte: kept, and none of the runtime's, the segment's or `TABLE`'s after the step.
  have hbyte : ∀ r ∈ errConstRegions, ∀ i < r.2,
      (c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome →
      m1.dmem.get? (r.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) ∧
        ¬ σ1.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ SegW c.sa h1 s1.seg c.pg c.n (r.1 + BitVec.ofNat 64 i) ∧
        ¬ TableMem tb1 (r.1 + BitVec.ofNat 64 i) := fun r hr i hi hm ↦ by
    obtain ⟨ho, hw, hseg, htb⟩ := (H.errConsts.2 r hr).2.2 i hi
    exact ⟨hs.keeps_entry hm ho hseg htb hw, hs.fresh_entry hown hm ho hseg htb⟩
  have hmap : ∀ pr ∈ ProverX64V3Clmul.Execute.errConsts, ∀ i < pr.2.length,
      (c.m0.dmem.get? (addrOf pr.1 + BitVec.ofNat 64 i)).isSome := fun pr hpr i hi ↦ by
    rw [H.errConsts.1 pr hpr i hi]; rfl
  refine ⟨H.toHFrame.at hs hr hdf hown, hloc, ⟨P, fun d hd ↦ hP.sites d fun p hp ↦
      (hd p hp).trans (hkeep p hp), fun d hd q hq ↦ hP.foot d (fun p hp ↦
      (hd p hp).trans (hkeep p hp)) q hq, fun p hp ↦ ?_, fun p hp ↦ (hfr p hp).1,
      fun p hp ↦ (hfr p hp).2.1, fun p hp ↦ (hfr p hp).2.2, fun p hp ↦ by
        rw [hW]; exact hP.w p hp⟩, ⟨fun pr hpr i hi ↦ ?_, fun r hr ↦ ?_⟩⟩
  · show (m1.dmem.get? p).isSome
    rw [hkeep p hp]; exact hP.mapped p hp
  · rw [show (c.at σ1 h1 s1 tb1 m1).m0 = m1 from rfl,
      (hbyte _ (List.mem_map_of_mem hpr) i hi (hmap pr hpr i hi)).1]
    exact H.errConsts.1 pr hpr i hi
  · obtain ⟨hnw, hap, -⟩ := H.errConsts.2 r hr
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hr
    refine ⟨hnw, hap, fun i hi ↦ ⟨(hbyte _ hr i hi (hmap pr hpr i hi)).2.1, ?_,
      (hbyte _ hr i hi (hmap pr hpr i hi)).2.2.1, (hbyte _ hr i hi (hmap pr hpr i hi)).2.2.2⟩⟩
    rw [hW]
    exact ((H.errConsts.2 _ hr).2.2 i hi).2.1

end

end ProverX64V3Clmul.Execute.SegWalk
