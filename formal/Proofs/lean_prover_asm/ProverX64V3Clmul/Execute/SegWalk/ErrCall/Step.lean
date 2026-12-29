module

public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Execute.SegWalk.Glue
import ProverAsm.Heavy

/-!
# An opcode handler's error call (x86-64): a step of the segment's machine, then the error

A handler that faults after it stepped the segment's machine (`SegStep` from its entry `m0` to
`m`, the runtime from `σ` to `σ1`) ends with a call that leaves the machine where it is and hands
out the error's blocks `eb` (`ExecError::new`: `ErrBody`'s frame, the machine held, the blocks
swapped). `opStep_of_err` composes the two into the `OpStep` of `OpErrOut`, the rows' blocks `rb`
kept and `eb` among the new.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame isNone_of_kept)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 σ2 : RtState} {sa : BitVec 64}
  {h h1 : SegHdrs} {s s1 : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb1 : Option GPowHdr} {W : BitVec 64 → Prop} {m0 m m2 : MachineData}

/-- **A frame whose writes and gifts were, but for what the runtime owned or what was unmapped,
`W'` and `G'`.** -/
theorem Frame.mono_src {W1 G1 W' G' : BitVec 64 → Prop} (hf : Frame rt σ σ1 W1 G1 m m2)
    (hW : ∀ p, W1 p → W' p ∨ σ.own p ∨ (m.dmem.get? p).isNone)
    (hG : ∀ p, G1 p → G' p ∨ σ.own p ∨ (m.dmem.get? p).isNone) :
    Frame rt σ σ1 W' G' m m2 := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨fun p hn hp ↦ hk p (fun h ↦ h.elim (hn ∘ .inl) fun h ↦ (hG p h).elim (hn ∘ .inr) fun h ↦ h.elim (hn ∘ .inl) fun h ↦
    ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hp h) hp, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · rcases hW p h with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · rcases hG p h with h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hG p h with h | h | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)

/-- **A step, then an error's call**: `hs0` from the handler's entry `m0` to `m`; from `m` to
`m2` a call that keeps the machine `s1` in its tables `h1` (`hf`, `hH`) and hands out the error's
blocks `eb` (`hls`, `hhd`), RSP as at the entry; the rows' blocks `rb` live at the entry and apart
from the machine's, `rb` and `eb` apart from the machine's and `TABLE`'s blocks after: one
`OpStep`, `rb` kept, `eb` new. -/
theorem opStep_of_err (hl : LiveApart σ m0.dmem) (hb : BlocksLive σ m0.dmem h.blocks)
    (hs0 : SegStep rt S σ sa h s pg pgt ga n gh tb W σ1 h1 s1 tb1 m0 m)
    (hown : s1.seg.own = s.seg.own) (hrsp : rspOf m = rspOf m0)
    (hf : Frame rt σ1 σ2 (fun p ↦ SegW sa h1 s1.seg pg n p ∨ TableMem tb1 p ∨ W p)
      (InRegions h1.blocks) m m2)
    (hH : SegHeld σ2 m2.dmem sa h1 s1 pg pgt ga n gh tb1) {eb : List Region}
    (hls : LiveSwap σ1 σ2 h1.blocks (h1.blocks ++ tableNew tb1 tb1 ++ eb))
    (hhd : ∀ b ∈ eb, b ∈ h1.blocks ∨ Handed S σ1 σ2 (InRegions h1.blocks) m m2 b.1 b.2)
    {rb : List Region} (hrb : ∀ b ∈ rb, b ∈ σ.live ∧ b ∉ h.blocks ∧ 0 < b.2)
    (hap : ∀ b ∈ rb ++ eb, ∀ r ∈ h1.blocks ++ tableNew tb tb1, Apart b.1 b.2 r.1 r.2)
    (hhk : HoleKept m m2) :
    OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ2 h1 s1 tb1 (rb ++ eb) m0 m2 := by
  have hla2 : LiveApart σ2 m2.dmem := hf.2.2.1
  -- A row block is none of the tables' after the step.
  have rbNot : ∀ b ∈ rb, b ∉ h1.blocks := fun b hb' hb1 ↦
    hs0.not_new hl hb (hrb b hb').1 (hrb b hb').2.1 (hrb b hb').2.2 hb1
  -- A block of `h1`, handed from the entry.
  have h1Handed : ∀ b ∈ h1.blocks, b ∈ h.blocks ++ rb ∨
      Handed S σ σ2 (fun p ↦ InRegions h.blocks p ∨ InRegions rb p) m0 m2 b.1 b.2 := by
    intro b hb1
    rcases hs0.handed b hb1 with hb0 | hd
    · exact .inl (List.mem_append_left _ hb0)
    · exact .inr (Handed.mono_gift (handed_later hd (hla2.2.2 _ (hH.live b hb1).1).1 fun p hp ↦
        not_own_of_live hla2 (hH.live b hb1).1 hp) fun _ h ↦ .inl h)
  have hfr : ∀ p, scratchRet m0 S p → ¬ scratchRet m S p →
      (m0.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ InRegions h.blocks p := fun p h1 h2 ↦
    absurd (by unfold scratchRet at h1 ⊢; rw [hrsp]; exact h1) h2
  refine ⟨?_, hH, hs0.g, hs0.table, fun b ↦ ?_, fun b hb' ↦ ?_, fun b hbt ↦ ?_, hs0.empty, hap,
    hs0.hole.trans hhk⟩
  · -- the frame: the step's, then the call's
    refine Frame.mono_src (ProverX64V3Clmul.KeccakGkr.Frame.trans hs0.frame hf) (fun p hp ↦ ?_)
      fun p hp ↦ ?_
    · rcases hp with (hp | hp | hp) | (hp | hp | hp)
      · exact .inl (.inl hp)
      · exact .inl (.inr (.inl hp))
      · exact .inl (.inr (.inr (.inl hp)))
      · rcases hp with hp | hp | hp
        · exact .inl (.inl (.inl hp))
        · rcases hs0.src hp with h' | h' | h'
          · exact .inr (.inl h')
          · exact .inr (.inr h')
          · exact .inl (.inl (.inr (.inl h')))
        · exact .inl (.inl (.inr (.inr (by
            unfold OwnCells segOwn at hp ⊢; rw [← hown]; exact hp))))
      · exact .inl (.inr (.inl hp))
      · exact .inl (.inr (.inr (.inl hp)))
    · rcases hp with hp | hp
      · exact .inl (.inl hp)
      · rcases hs0.src hp with h' | h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr h')
        · exact .inl (.inl h')
  · -- the live blocks: `h1`'s, the rows', the error's, `TABLE`'s new ones
    have hr : b ∈ rb → b ∈ σ.live ∧ b ∉ h.blocks ∧ b ∉ h1.blocks := fun hr ↦
      ⟨(hrb b hr).1, (hrb b hr).2.1, rbNot b hr⟩
    rw [hls b, hs0.live b, tableNew_self]
    simp only [List.mem_append, List.append_nil]
    tauto
  · -- the new blocks
    rcases List.mem_append.1 hb' with hb1 | hb'
    · exact h1Handed b hb1
    rcases List.mem_append.1 hb' with hr | he
    · exact .inl (List.mem_append_right _ hr)
    rcases hhd b he with hb1 | hd
    · exact h1Handed b hb1
    · exact .inr (Handed.mono_gift (handed_earlier hd hs0 hfr) fun _ h ↦ .inl h)
  · -- `TABLE`'s new blocks
    obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
    exact Handed.mono_gift (handed_later (hs0.tableHanded b hbt) (hla2.2.2 _ (SegHeld.table_live (hx ▸ hH) hbx)).1 fun p hp ↦
      not_own_of_live hla2 (SegHeld.table_live (hx ▸ hH) hbx) hp) fun _ h ↦ .inl h

end

#guard_axioms opStep_of_err

end ProverX64V3Clmul.Execute.SegWalk
