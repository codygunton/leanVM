module

public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Execute.SegWalk.Glue

/-!
# A step of the segment's machine, then the row's push: one `OpStep`

The handler steps the segment's machine (`SegStep` from its entry `m0` to `m`), then pushes its row:
a run from `m` to `m2` that writes only its own bytes `W` and the rows' blocks `rb`, which it may
give back to the runtime (the chunks' `Vec` grown), and hands out new blocks (a chunk's `malloc`):
the rows' blocks go from `rb` to `rb'` (`LiveSwap`), the machine's bytes kept. `opStep_of_push`
composes the two into the `OpStep` of `OpNext`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 σ2 : RtState} {sa : BitVec 64}
  {h h1 : SegHdrs} {s s1 s2 : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb1 : Option GPowHdr} {W : BitVec 64 → Prop} {m0 m m2 : MachineData}

/-- **A block handed by the push** (its gift `G`) was handed from the handler's entry, its gift
`G` or the old tables' blocks. -/
theorem handed_push {G : BitVec 64 → Prop} {b : BitVec 64} {k : Nat}
    (hd : Handed S σ1 σ2 G m m2 b k)
    (hs0 : SegStep rt S σ sa h s pg pgt ga n gh tb W σ1 h1 s1 tb1 m0 m)
    (hrsp : rspOf m = rspOf m0) :
    Handed S σ σ2 (fun p ↦ InRegions h.blocks p ∨ G p) m0 m2 b k := by
  refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
  obtain ⟨hsrc, hno, hsr⟩ := hd.2.2 i hi
  refine ⟨?_, hno, fun hs ↦ hsr (by unfold scratchRet at hs ⊢; rw [hrsp]; exact hs)⟩
  rcases hsrc with h' | h' | h'
  · rcases hs0.own h' with h'' | h'' | h''
    · exact .inl h''
    · exact .inr (.inl h'')
    · exact .inr (.inr (.inl h''))
  · rcases hs0.frame.none_at h' with (h'' | h'') | h''
    · exact .inl h''
    · exact .inr (.inr (.inl h''))
    · exact .inr (.inl h'')
  · exact .inr (.inr (.inr h'))

/-- **A step, then the row's push**: `hs0` from the handler's entry `m0` to `m` (RSP as at the
entry); from `m` to `m2` a run that writes `W` and the rows' blocks `rb`, gives back only those,
keeps the machine (`hH`, the same tables) and swaps `rb` for `rb'`, each new one handed out; the
rows' blocks live at the entry, apart from the machine's and `TABLE`'s new ones, the new rows'
blocks apart from the machine's and `TABLE`'s: one `OpStep`. -/
theorem opStep_of_push (hl : LiveApart σ m0.dmem) (hb : BlocksLive σ m0.dmem h.blocks)
    (hs0 : SegStep rt S σ sa h s pg pgt ga n gh tb W σ1 h1 s1 tb1 m0 m)
    (hrsp : rspOf m = rspOf m0) {rb rb' : List Region}
    (hf : Frame rt σ1 σ2 (fun p ↦ W p ∨ InRegions rb p) (InRegions rb) m m2) (hk2 : Kept m.dmem m2.dmem)
    (hH : SegHeld σ2 m2.dmem sa h1 s2 pg pgt ga n gh tb1) (hg : s2.mem.g = s1.mem.g)
    (hls : LiveSwap σ1 σ2 rb rb')
    (hhd : ∀ b ∈ rb', b ∈ rb ∨ Handed S σ1 σ2 (InRegions rb) m m2 b.1 b.2)
    (hrb : ∀ b ∈ rb, b ∈ σ.live ∧ b ∉ h.blocks ∧ 0 < b.2)
    (hrbT : ∀ b ∈ rb, b ∉ tableNew tb tb1)
    (hap : ∀ b ∈ rb', ∀ r ∈ h1.blocks ++ tableNew tb tb1, Apart b.1 b.2 r.1 r.2)
    (hhk : HoleKept m m2) :
    OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ2 h1 s2 tb1 rb' m0 m2 := by
  have hla2 : LiveApart σ2 m2.dmem := hf.2.2.1
  -- A row block is none of the tables' after the step.
  have rbNot : ∀ b ∈ rb, b ∉ h1.blocks := fun b hb' hb1 ↦
    hs0.not_new hl hb (hrb b hb').1 (hrb b hb').2.1 (hrb b hb').2.2 hb1
  refine ⟨?_, hH, hg.trans hs0.g, hs0.table, fun b ↦ ?_, fun b hb' ↦ ?_, fun b hbt ↦ ?_,
    hs0.empty, hap, hs0.hole.trans hhk⟩
  · -- the frame: the step's, then the push's
    refine (ProverX64V3Clmul.KeccakGkr.Frame.trans hs0.frame hf).mono (fun p hp ↦ ?_)
      fun p hp ↦ ?_
    · rcases hp with (hp | hp | hp) | (hp | hp)
      · exact .inl hp
      · exact .inr (.inl hp)
      · exact .inr (.inr (.inl hp))
      · exact .inr (.inr (.inl hp))
      · exact .inr (.inr (.inr hp))
    · exact hp
  · -- the live blocks
    rw [hls b, hs0.live b]
    simp only [List.mem_append]
    constructor
    · rintro (⟨(⟨hbl, hbh⟩ | hb1 | hbt), hnr⟩ | hn)
      · exact .inl ⟨hbl, fun h' ↦ h'.elim hbh hnr⟩
      · exact .inr (.inl (.inl hb1))
      · exact .inr (.inr hbt)
      · exact .inr (.inl (.inr hn))
    · rintro (⟨hbl, hbh⟩ | (hb1 | hn) | hbt)
      · exact .inl ⟨.inl ⟨hbl, fun h' ↦ hbh (.inl h')⟩, fun h' ↦ hbh (.inr h')⟩
      · exact .inl ⟨.inr (.inl hb1), fun hr ↦ rbNot b hr hb1⟩
      · exact .inr hn
      · exact .inl ⟨.inr (.inr hbt), fun hr ↦ hrbT b hr hbt⟩
  · -- the new blocks
    rcases List.mem_append.1 hb' with hb1 | hn
    · rcases hs0.handed b hb1 with hb0 | hd
      · exact .inl (List.mem_append_left _ hb0)
      · refine .inr ?_
        have hd2 := handed_later hd (fun i hi ↦ hk2 _ (hd.1 i hi)) fun p hp ↦ not_own_of_live hla2 (hH.live b hb1).1 hp
        exact ⟨hd2.1, hd2.2.1, fun i hi ↦ ⟨(hd2.2.2 i hi).1.imp_right (·.imp_right .inl),
          (hd2.2.2 i hi).2⟩⟩
    · rcases hhd b hn with hr | hd
      · exact .inl (List.mem_append_right _ hr)
      · exact .inr (handed_push hd hs0 hrsp)
  · -- `TABLE`'s new blocks
    obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
    have hd2 := handed_later (hs0.tableHanded b hbt) (fun i hi ↦ hk2 _ ((hs0.tableHanded b hbt).1 i hi)) fun p hp ↦
      not_own_of_live hla2 (SegHeld.table_live (hx ▸ hH) hbx) hp
    exact ⟨hd2.1, hd2.2.1, fun i hi ↦ ⟨(hd2.2.2 i hi).1.imp_right (·.imp_right .inl),
      (hd2.2.2 i hi).2⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
