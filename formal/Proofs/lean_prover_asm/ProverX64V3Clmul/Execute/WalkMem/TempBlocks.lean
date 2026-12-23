module

public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s handlers: temporary heap blocks (x86-64)

A handler that allocates blocks for its own use (`KECCAK`'s placed write: the cells' `Vec<u32>`,
the prior words, `place_value`'s result) holds them live across the calls it makes and frees them
before it ends. Its run from the op's entry `m0` is a `Step` from the entry's state `s0` that hands
out those blocks (`eb`), as an error's blocks are handed out (`walk::<Segment>`'s `OpStep`, its
error's blocks `ef`):

- `Step.trans_eb` (`StepTrans.lean`): a step handing out blocks, then another, is one step;
- `Step.of_tempWrites`: the handler's own writes into the blocks it holds keep the step;
- `Step.free`: `free` of one of them takes it out of the blocks the step hands out.

- `Step.of_spill`: the handler's spills keep the step;
- `On.of_free`: the loop after `free` of a temporary block (`On.of_swap`).

- `On.of_malloc`: `malloc` is a call that writes no frame byte and hands out its block, if any
  (`On.of_frameCallW`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame Frame.ext Frame.live_off)
open ProverX64V3Clmul.Execute.SegWalk (handed_byte handed_later)

@[expose] public section

variable [Host] {c : Ctx} {s0 s : LS} {L0 : Nat} {eb : List Region} {m0 m : MachineData}

/-- A block a step hands out is live after it. -/
theorem Step.eb_live (h : Step c s0 s eb m0 m) {b : Region} (hb : b ∈ eb) : b ∈ s.σ.live :=
  (h.live b).2 (.inr (List.mem_append_right _ hb))

/-- **The handler's writes into the blocks it holds**: a step from the entry that hands out `eb`,
then memory changed only in `eb`'s blocks, is a step to the same state. -/
theorem Step.of_tempWrites (h : Step c s0 s eb m0 m) {m' : MachineData} (hk : Kept m.dmem m'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → InRegions eb p) :
    Step c s0 s eb m0 m' := by
  have hoff : ∀ p, W p → ¬ s.σ.own p ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun p hp ↦ by
    obtain ⟨b, hb, hpb⟩ := hW p hp
    exact h.frame.live_off (h.eb_live hb) hpb
  obtain ⟨hk', hinv, hla, hso, ho, hgs⟩ := h.frame.ext hk hs (fun p hp ↦ (hoff p hp).1)
    fun l hl i hi hw ↦ (hoff _ hw).2 l hl i hi rfl
  refine ⟨⟨hk', hinv, hla, fun p hp ↦ hso p fun h' ↦ hp ?_, ho, hgs⟩, h.live, fun b hb ↦ ?_,
    h.table, h.g⟩
  · rcases h' with h' | (h' | h') | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · obtain ⟨b, hb, hpb⟩ := hW p h'
      rcases h.handed b (List.mem_append_right _ hb) with hb0 | hd
      · exact .inr (.inr (.inl ⟨b, hb0, hpb⟩))
      · rcases (handed_byte hd hpb).1 with h'' | h'' | h''
        · exact .inl h''
        · exact .inr (.inr (.inr h''))
        · exact .inr (.inr (.inl h''))
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · rcases h.handed b hb with hb0 | hd
    · exact .inl hb0
    · exact .inr (handed_later hd hk fun p hp ↦
        (h.frame.live_off ((h.live b).2 (.inr hb)) hp).1)

/-- **`free` of a block the step hands out** (`free_call`'s `Frame`, called at RSP `R - 8`, the
block given back): the step hands out the others. The block is none of the entry's, not empty,
and none of the step's other blocks. -/
theorem Step.free (hon0 : On c s0 L0 m0) (h : Step c s0 s eb m0 m) {b : Region} (hb : b ∈ eb)
    (hbs0 : b ∉ s0.blocks) (hpos : 0 < b.2)
    (hbs : b ∉ s.blocks ++ tableNew s0.tb s.tb ++ eb.erase b) (hrsp : rspOf m = c.R - 8#64)
    {σ' : RtState} {m' : MachineData}
    (hF : Frame c.rt s.σ σ' (scratch m c.S) (InRange b.1 b.2) m m')
    (hl : σ'.live = s.σ.live.erase b) :
    Step c s0 { s with σ := σ' } (eb.erase b) m0 m' := by
  have hla := h.frame.2.2.1
  -- The block was not live at the entry: the step handed it out.
  have hbh : Handed (c.S + 8) s0.σ s.σ (InRegions s0.blocks) m0 m b.1 b.2 := by
    rcases h.handed b (List.mem_append_right _ hb) with hb0 | hd
    · exact absurd hb0 hbs0
    · exact hd
  have hb0 : b ∉ s0.σ.live := fun hbl ↦ Step.not_handed hon0 hbl hbs0 hpos hbh
  have hlive : LiveSwap s0.σ σ' s0.blocks (s.blocks ++ tableNew s0.tb s.tb ++ eb.erase b) := by
    intro b'
    rw [hl, mem_erase_apart hla.2.1 hpos, h.live b']
    constructor
    · rintro ⟨h0 | h1, hne⟩
      · exact .inl h0
      · simp only [List.mem_append] at h1 ⊢
        rcases h1 with h1 | h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (List.mem_erase_of_ne hne |>.2 h1))
    · rintro (h0 | h1)
      · exact ⟨.inl h0, fun e ↦ hb0 (e ▸ h0.1)⟩
      · refine ⟨.inr ?_, fun e ↦ hbs (e ▸ h1)⟩
        simp only [List.mem_append] at h1 ⊢
        rcases h1 with h1 | h1
        · exact .inl h1
        · exact .inr (List.mem_of_mem_erase h1)
  refine ⟨?_, hlive, fun b' hb' ↦ ?_, h.table, h.g⟩
  · -- memory: the callee's stack, and the block, handed out from the entry
    refine frame_absorb (G' := InRange b.1 b.2)
      ((Frame.trans h.frame hF).mono (fun p hp ↦ ?_) (fun _ h ↦ h)) fun p hp ↦
        (handed_byte hbh hp).1
    rcases hp with hp | hp
    · exact hp
    · exact .inr (.inr (scratch_callee' hrsp hp))
  · have hm : b' ∈ s.blocks ++ tableNew s0.tb s.tb ++ eb := by
      simp only [List.mem_append] at hb' ⊢
      rcases hb' with hb' | hb'
      · exact .inl hb'
      · exact .inr (List.mem_of_mem_erase hb')
    rcases h.handed b' hm with hb0' | hd
    · exact .inl hb0'
    · exact .inr (handed_later hd hF.1 fun p hp ↦
        (hF.live_off ((hlive b').2 (.inr hb')) hp).1)

/-- **The handler's spills after a step** keep the step: they are frame bytes. -/
theorem Step.of_spill {L : Nat} (h0 : Step c s0 s eb m0 m) (h : On c s L m) {m1 : MachineData}
    (hsl : SpillLeaf c s m m1) : Step c s0 s eb m0 m1 := by
  obtain ⟨W', F, hW'⟩ := h.spill_frame (ProverX64V3Clmul.KeccakGkr.Frame.refl
    (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl
  refine ⟨(h0.frame.trans F).mono (fun p hp ↦ ?_) (fun p hp ↦ hp.elim id False.elim), h0.live,
    fun b hb ↦ ?_, h0.table, h0.g⟩
  · rcases hp with hp | hp
    · exact hp
    · exact .inl ⟨_, List.mem_cons_self, (hW' p hp).1⟩
  · rcases h0.handed b hb with hb0 | hd
    · exact .inl hb0
    · exact .inr (handed_later hd F.1 fun p hp ↦ (handed_byte hd hp).2.1)

/-- **The loop after `free` of a temporary block** (`On.of_swap`, nothing swapped, the block taken
back): from the loop's state `s` at `m`, the handler's spills and the call (RSP `R - 8`), `free`
gives the block `b` (apart from what the loop holds, `TempOff`) and returns (RSP `R`) with `b` no
longer live: the loop holds `s` with the runtime's new state, the handler's locals kept. The step
is `Step.free`'s (after `Step.of_spill`). -/
theorem On.of_free {L : Nat} {m m1 m' : MachineData} (h : On c s L m) (hsl : SpillLeaf c s m m1)
    (hrsp : rspOf m1 = c.R - 8#64) {b : Region} (hT : TempOff c s [b]) (hpos : 0 < b.2)
    {σ' : RtState} (hF : Frame c.rt s.σ σ' (scratch m1 c.S) (InRange b.1 b.2) m1 m')
    (hl : σ'.live = s.σ.live.erase b) (hrsp' : rspOf m' = c.R) (hdf : m'.df = false) :
    On c { s with σ := σ' } L m' ∧ KeepsLocals c false m m' := by
  obtain ⟨W', F1, hW'⟩ := h.spill_frame (ProverX64V3Clmul.KeccakGkr.Frame.refl
    (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl
  have F : Frame c.rt s.σ σ' (fun p ↦ W' p ∨ scratch m1 c.S p) (InRegions ([] ++ [b])) m m' :=
    (F1.trans hF).mono (fun _ hp ↦ hp) fun p hp ↦
      hp.elim False.elim fun hp ↦ ⟨b, List.mem_singleton_self b, hp⟩
  have hls : LiveSwap s.σ σ' ([] ++ [b]) [] := fun b' ↦ by
    rw [hl, mem_erase_apart h.rt.2.2.1.2.1 hpos]
    simp
  have hnil : ∀ {r : Region}, r ∉ ([] : List Region) := fun hr ↦ absurd hr List.not_mem_nil
  exact h.of_swap (X := fun _ ↦ False) (Ob := []) (N := []) (KB := s.blocks) (es' := s.es)
    (ks' := s.ks) (rh' := s.rh) (hk' := s.hk) F
    (fun p hp ↦ hp.elim (fun hp ↦ .inr (.inl (hW' p hp))) fun hp ↦ .inl (scratch_callee' hrsp hp))
    (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun p hp ↦ (hp.elim id fun ⟨_, hr, _⟩ ↦ hnil hr).elim)
    (fun ag ↦ let H' := h.held.of_agree F.1 fun p hp ↦ ag p hp id fun ⟨_, hr, _⟩ ↦ hnil hr
      ⟨H'.rows, H'.lanes, H'.held⟩)
    hrsp' hdf (by rw [List.nil_append]) (by rw [List.nil_append]; exact List.Perm.refl _) hls
    (fun _ hr ↦ absurd hr hnil) (fun _ hr ↦ absurd hr hnil) List.Pairwise.nil
    (fun _ hr ↦ absurd hr hnil) hT fun b' hb' ↦ by rw [List.mem_singleton.1 hb']; exact hpos

/-- **`malloc(n)` from the loop** (`n > 0`): from the loop's state `s` at `m0`, the handler's
spills (`W0`) and the call (RSP `R - 8`), `malloc` returns (RSP `R`) with RAX the block or null:
the loop holds the state with the runtime's new state, a `Step` from `m0` handing out the block
(none if null), which is none of the loop's; the frame kept. -/
theorem On.of_malloc {L : Nat} {m0 m m' : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {σ' : RtState} {n : Nat} {al : BitVec 64 → Prop}
    (hal : Allocated c.rt c.S s.σ σ' m m' (reg m' .rax) n al) (hdf' : m'.df = false)
    (hrsp' : rspOf m' = c.R) (hn : 0 < n) (hbaby : BabyBlocksPos) :
    ∃ (σ'' : RtState) (tb' : Option GPowHdr),
      On c { s with σ := σ'', tb := tb' } L m' ∧
      Step c s { s with σ := σ'', tb := tb' }
        (if reg m' .rax = 0 then [] else [(reg m' .rax, n)]) m0 m' ∧
      (∀ b ∈ (if reg m' .rax = 0 then [] else [(reg m' .rax, n)]), b ∉ s.blocks) ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨hpost, hcase⟩ := hal
  have key : LiveSwap s.σ σ' [] (if reg m' .rax = 0 then [] else [(reg m' .rax, n)]) ∧
      (∀ b ∈ (if reg m' .rax = 0 then [] else [(reg m' .rax, n)]),
        Handed c.S s.σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
      ∀ b ∈ (if reg m' .rax = 0 then [] else [(reg m' .rax, n)]), 0 < b.2 := by
    by_cases h0 : reg m' .rax = 0
    · simp only [h0, ↓reduceIte]
      rcases hcase with ⟨-, hl⟩ | ⟨hne, -⟩
      · exact ⟨fun b ↦ by rw [hl]; simp, by simp, by simp⟩
      · exact absurd h0 hne
    · simp only [h0, ↓reduceIte]
      rcases hcase with ⟨h0', -⟩ | ⟨-, hd, -, hl⟩
      · exact absurd h0' h0
      · refine ⟨fun b ↦ by rw [hl]; simp [or_comm], fun b hb ↦ ?_, fun b hb ↦ ?_⟩
        · rw [List.mem_singleton.1 hb]; exact hd
        · rw [List.mem_singleton.1 hb]; exact hn
  obtain ⟨σ'', tb', hon, hstep, hfresh, hkeep⟩ :=
    h.of_frameCallW hrsp hdf hk0 hs0 hW0 (W := fun _ ↦ False) (fun _ h ↦ h.elim) hpost hdf'
      (fun _ h ↦ h.elim) key.1 key.2.1 key.2.2 hrsp' hbaby
  exact ⟨σ'', tb', hon, hstep, hfresh, fun p hp ↦ hkeep p hp id⟩

end

#guard_axioms On.of_malloc
#guard_axioms Step.of_tempWrites
#guard_axioms Step.free
#guard_axioms Step.of_spill
#guard_axioms On.of_free

end ProverX64V3Clmul.Execute.WalkMem
