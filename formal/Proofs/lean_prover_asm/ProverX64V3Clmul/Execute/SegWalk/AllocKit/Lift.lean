module

public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverX64V3Clmul.Execute.SegWalk.Glue

/-!
# `walk::<Segment>`'s hints: a piece's end lifted to the handler's entry

A handler runs pieces one after the other (`GetKit`'s observe, `GLog`'s `g_log_below`, the
allocation path at 4242), each stated over a context at its own entry: the handler's context `c`
with the machine stepped so far (`HCtx.after`). Its writes (`W_after`) are the handler's when RSP
is the loop's. `HandlerNext.of_step`: a piece's next hint, after a step from the handler's entry,
is the handler's; `ErrOut.of_step`, its error exit.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The handler's context after a step** to the runtime `σ'`, the tables `h'`, the machine `s'`,
`TABLE` `tb'`, at the machine `m`. -/
def HCtx.after (c : HCtx) (σ' : RtState) (h' : SegHdrs) (s' : SegMem GPow) (tb' : Option GPowHdr)
    (m : MachineData) : HCtx :=
  { c with σ := σ', h := h', s := s', tb := tb', m0 := m }

end

public section

variable [Kraken.Labels] {c : HCtx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {m1 : MachineData}

omit [Kraken.Labels] in
/-- **A later piece writes what the handler writes**, RSP the same. -/
theorem W_after (hr : rspOf m1 = rspOf c.m0) : (c.after σ1 h1 s1 tb1 m1).W = c.W := by
  funext p
  simp only [HCtx.W, HCtx.after, scratchRet, hr]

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
    (hN : HandlerNext (c.after σ1 h1 s1 tb1 m1) fw' kept s' m) : HandlerNext c fw kept s' m := by
  have hr0 : rspOf m1 = rspOf c.m0 := hr.trans H.rsp.symm
  obtain ⟨σ2, h2, tb2, hs2⟩ := hN.step
  rw [show (c.after σ1 h1 s1 tb1 m1).W = c.W from W_after hr0] at hs2
  refine
    { rsp := hN.rsp
      saved := fun r hr' ↦ (hN.saved r hr').trans (hsaved r hr')
      df := hN.df
      keep := fun p hp hf ↦ (hN.keep p hp fun h ↦ hf (hfw p h)).trans (hkeep p hp hf)
      step := ⟨σ2, h2, tb2, (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 hown
        fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rwa [hr0]) h2).mono
        fun p hp ↦ hp.elim id id⟩ }

/-- **A piece's error exit is the handler's**: a step from the handler's entry to `m1`, then the
piece from `m1` to an error exit, writing in the frame only within `fw`; none of the error's
blocks a block `TABLE` gained in the first step (`heb`). -/
theorem ErrOut.of_step (H : HFrame c) {fw fw' : BitVec 64 → Prop} {kept : List Reg64}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m1)
    (hr : rspOf m1 = c.R) (hown : s1.seg.own = c.s.seg.own)
    (hsaved : ∀ r ∈ kept, reg m1 r = reg c.m0 r)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw p →
      m1.dmem.get? p = c.m0.dmem.get? p)
    (hfw : ∀ p, fw' p → fw p) {s' : SegMem GPow} {Res : List Region → MachineData → Prop}
    {m : MachineData} (hE : ErrOut (c.after σ1 h1 s1 tb1 m1) fw' kept s' Res m)
    (heb : ∀ eb, Res eb m → ∀ b ∈ eb, b ∉ tableNew c.tb tb1) : ErrOut c fw kept s' Res m := by
  have hr0 : rspOf m1 = rspOf c.m0 := hr.trans H.rsp.symm
  have hW : (c.after σ1 h1 s1 tb1 m1).W = c.W := W_after hr0
  obtain ⟨σ', h', tb', eb, hF2, hheld, hg, hts2, hlv, hhd, hth, hem, hfresh, hres⟩ := hE.err
  rw [show (c.after σ1 h1 s1 tb1 m1).rt = c.rt from rfl, hW] at hF2
  change ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ'
    (fun p ↦ SegW c.sa h1 s1.seg c.pg c.n p ∨ TableMem tb' p ∨ c.W p) (InRegions h1.blocks) m1 m
    at hF2
  change SegHeld σ' m.dmem c.sa h' s' c.pg c.pgt c.ga c.n c.gh tb' at hheld
  change s'.mem.g = s1.mem.g at hg
  change TableStep tb1 tb' at hts2
  change LiveSwap σ1 σ' h1.blocks (h'.blocks ++ tableNew tb1 tb' ++ eb) at hlv
  change ∀ b ∈ h'.blocks ++ eb,
    b ∈ h1.blocks ∨ Handed (c.S + 8) σ1 σ' (InRegions h1.blocks) m1 m b.1 b.2 at hhd
  change ∀ b ∈ tableNew tb1 tb', Handed (c.S + 8) σ1 σ' (InRegions h1.blocks) m1 m b.1 b.2 at hth
  change ∀ e ∈ emptyCtrls h', e ∈ emptyCtrls h1 at hem
  change ∀ b ∈ eb, b ∉ h'.blocks ++ tableNew tb1 tb' at hfresh
  have hl := H.on.rt.2.2.1
  have hb := H.on.held.live
  have hk1 : Kept c.m0.dmem m1.dmem := hs.frame.1
  have hunm : ∀ p, (m1.dmem.get? p).isNone → (c.m0.dmem.get? p).isNone :=
    fun p hp ↦ ProverX64V3Clmul.KeccakGkr.isNone_of_kept hk1 hp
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
    · exact .inr (.inl (hunm p hp))
    · exact hs.src hp
  refine
    { rsp := hE.rsp
      saved := fun r hr' ↦ (hE.saved r hr').trans (hsaved r hr')
      df := hE.df
      keep := fun p hp hf ↦ (hE.keep p hp fun h ↦ hf (hfw p h)).trans (hkeep p hp hf)
      err := ⟨σ', h', tb', eb, ⟨fun p hp ↦ hF2.1 p (hk1 p hp), hF2.2.1, hF2.2.2.1, ?_, ?_,
        hF2.2.2.2.2.2⟩, hheld, hg.trans hs.g, hts, ?_, ?_, ?_, fun e he ↦ hs.empty e (hem e he),
        ?_, hres⟩ }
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
      · exact hp' (.inr (.inr (.inr (hunm p h'))))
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
      · exact .inr (handed_later hd hF2.1 fun p hp ↦ by
          have hlive : b ∈ σ'.live := (hlv b).2 (by
            rcases List.mem_append.1 hb2 with h | h
            · exact .inr (List.mem_append_left _ (List.mem_append_left _ h))
            · exact .inr (List.mem_append_right _ h))
          exact not_own_of_live hF2.2.2.1 hlive hp)
    · exact .inr (handed_earlier hd hs hfr)
  · -- `TABLE`'s new blocks
    intro b hbt
    rcases (tableNew_trans hs.table hts2).1 hbt with hbt1 | hbt2
    · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt1
      have hx2 : tb' = some x := hts2 (by rw [hx]; rfl) ▸ hx
      exact handed_later (hs.tableHanded b hbt1) hF2.1 fun p hp ↦
        not_own_of_live hF2.2.2.1 (SegHeld.table_live (hx2 ▸ hheld) hbx) hp
    · exact handed_earlier (hth b hbt2) hs hfr
  · -- the error's blocks are none of the machine's or `TABLE`'s new ones
    intro b hbe hbin
    rcases List.mem_append.1 hbin with h | h
    · exact hfresh b hbe (List.mem_append_left _ h)
    · rcases (tableNew_trans hs.table hts2).1 h with h | h
      · exact heb eb hres b hbe h
      · exact hfresh b hbe (List.mem_append_right _ h)

end

end ProverX64V3Clmul.Execute.SegWalk
