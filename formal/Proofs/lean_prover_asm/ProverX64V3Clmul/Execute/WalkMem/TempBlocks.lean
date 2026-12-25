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
- `TempSafe`: a temporary block apart from what the loop holds; `TempSafe.of_step`: a step keeps it
  (its bytes too);
- `On.of_free`: the loop after `free` of a temporary block (`On.of_swap`).

- `On.of_alloc`, `Step.of_alloc`, `TempSafe.of_alloc`: `malloc` from the loop, the state exact
  (`On.of_swap` with the block handed out fresh), its block a temporary one.
- `On.of_malloc`: `malloc` is a call that writes no frame byte and hands out its block, if any
  (`On.of_frameCallW`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame Frame.live_off not_isNone_of_isSome isNone_of_kept)
open ProverX64V3Clmul.Execute.SegWalk (handed_byte handed_later mapped_byte)

/-- **Writes at the end of a `Frame`**: bytes the runtime does not own, none of its GOT slots. -/
private theorem frame_ext [Kraken.Labels] {rt : Runtime} {σ σc : RtState}
    {W W' G : BitVec 64 → Prop} {m0 d d' : MachineData} (hf : Frame rt σ σc W G m0 d)
    (hk : Kept d.dmem d'.dmem) (hw : SameOutside d.dmem d'.dmem W') (hown : ∀ p, W' p → ¬ σc.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W' (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σc (fun p ↦ W p ∨ W' p) G m0 d' := by
  obtain ⟨hk0, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨fun p hp ↦ hk p (hk0 p hp), rt.inv_frame σc _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ ?_, ho,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hw hgot⟩
  refine (hw p fun h ↦ hp (.inr (.inl (.inr h)))).trans (hs p fun h ↦ hp ?_)
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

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
  obtain ⟨hk', hinv, hla, hso, ho, hgs⟩ := frame_ext h.frame hk hs (fun p hp ↦ (hoff p hp).1)
    fun l hl i hi hw ↦ (hoff _ hw).2 l hl i hi rfl
  refine ⟨⟨hk', hinv, hla, fun p hp ↦ hso p fun h' ↦ hp ?_, ho, hgs⟩, h.live, fun b hb ↦ ?_,
    h.table, h.g, h.mask⟩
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
block given back): the step hands out the others. The block is not empty, and none of the step's
other blocks. -/
theorem Step.free (hon0 : On c s0 L0 m0) (h : Step c s0 s eb m0 m) {b : Region} (hb : b ∈ eb)
    (hpos : 0 < b.2)
    (hbs : b ∉ s.blocks ++ tableNew s0.tb s.tb ++ eb.erase b) (hrsp : rspOf m = c.R - 8#64)
    {σ' : RtState} {m' : MachineData}
    (hF : Frame c.rt s.σ σ' (scratch m c.S) (InRange b.1 b.2) m m')
    (hl : σ'.live = s.σ.live.erase b) :
    Step c s0 { s with σ := σ' } (eb.erase b) m0 m' := by
  have hla := h.frame.2.2.1
  -- Unless one of the entry's blocks, the step handed it out; it was not live at the entry.
  have hbh : b ∉ s0.blocks → Handed (c.S + 8) s0.σ s.σ (InRegions s0.blocks) m0 m b.1 b.2 :=
    fun hbs0 ↦ by
      rcases h.handed b (List.mem_append_right _ hb) with hb0 | hd
      · exact absurd hb0 hbs0
      · exact hd
  have hb0 : b ∈ s0.σ.live → b ∈ s0.blocks := fun hbl ↦ by
    by_contra hbs0
    exact Step.not_handed hon0 hbl hbs0 hpos (hbh hbs0)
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
      · exact ⟨.inl h0, fun e ↦ by subst e; exact h0.2 (hb0 h0.1)⟩
      · refine ⟨.inr ?_, fun e ↦ hbs (e ▸ h1)⟩
        simp only [List.mem_append] at h1 ⊢
        rcases h1 with h1 | h1
        · exact .inl h1
        · exact .inr (List.mem_of_mem_erase h1)
  refine ⟨?_, hlive, fun b' hb' ↦ ?_, h.table, h.g, h.mask⟩
  · -- memory: the callee's stack, and the block, one of the entry's or handed out from it
    refine frame_absorb (G' := InRange b.1 b.2)
      ((Frame.trans h.frame hF).mono (fun p hp ↦ ?_) (fun _ h ↦ h)) fun p hp ↦ ?_
    · rcases hp with hp | hp
      · exact hp
      · exact .inr (.inr (scratch_callee' hrsp hp))
    · by_cases hbs0 : b ∈ s0.blocks
      · exact .inr (.inr ⟨b, hbs0, hp⟩)
      · exact (handed_byte (hbh hbs0) hp).1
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
    fun b hb ↦ ?_, h0.table, h0.g, h0.mask⟩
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
  have hls : LiveSwap s.σ σ' ([] ++ [b]) ([] ++ []) := fun b' ↦ by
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
    (fun _ hr ↦ absurd hr hnil) hT (fun b' hb' ↦ by rw [List.mem_singleton.1 hb']; exact hpos)
    fun _ hr ↦ absurd hr hnil

/-! ## A temporary block's safety -/

/-- **A temporary block at the loop's state `s` in `m`** (one the handler holds, handed out after
the op's entry): not empty, its bytes mapped, none the runtime's, none `Held` reads, in none of
the loop's regions or the constants, off the callees' stack. -/
def TempSafe (c : Ctx) (s : LS) (m : MachineData) (b : Region) : Prop :=
  0 < b.2 ∧ ∀ p, InRange b.1 b.2 p → (m.dmem.get? p).isSome ∧ ¬ s.σ.own p ∧
    ¬ HeldReads c s p ∧ ¬ InRegions (s.regions c) p ∧ ¬ InRegions constRegs p ∧
    ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p

/-- A temporary block is apart from what the loop holds (`TempOff`). -/
theorem TempSafe.tempOff {m : MachineData} {b : Region} (h : TempSafe c s m b) :
    TempOff c s [b] := by
  unfold TempOff
  intro p hp
  obtain ⟨b', hb', hp⟩ := hp
  rw [List.mem_singleton.1 hb'] at hp
  obtain ⟨-, -, h1, h2, h3, h4⟩ := h.2 p hp
  exact ⟨h1, h2, h3, h4⟩

/-- **A step keeps a temporary block**: its bytes, and its safety at the step's end. -/
theorem TempSafe.of_step {L' : Nat} {s s' : LS} {eb : List Region} {m m' : MachineData}
    (hon' : On c s' L' m') (h : Step c s s' eb m m') {b : Region} (hb : TempSafe c s m b) :
    TempSafe c s' m' b ∧ ∀ p, InRange b.1 b.2 p → m'.dmem.get? p = m.dmem.get? p := by
  have key : ∀ p, InRange b.1 b.2 p → ¬ TableMem s'.tb p ∧ ¬ InRegions s'.blocks p ∧
      m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    obtain ⟨hm, ho, hR, hreg, -, hst⟩ := hb.2 p hp
    have hB : ¬ InRegions s.blocks p := fun h' ↦
      hreg (inRegions_mono (fun r hr ↦ List.mem_append_right _ hr) h')
    have hF : ¬ InRegions c.fixedRegs p := fun h' ↦
      hreg (inRegions_mono (fun r hr ↦ List.mem_append_left _ hr) h')
    have hnew : ∀ b' ∈ s'.blocks ++ tableNew s.tb s'.tb ++ eb, ¬ InRange b'.1 b'.2 p :=
      fun b' hb' hin ↦ by
        rcases h.handed b' hb' with h0 | hd
        · exact hB ⟨b', h0, hin⟩
        · rcases (handed_byte hd hin).1 with h1 | h1 | h1
          · exact ho h1
          · exact not_isNone_of_isSome hm h1
          · exact hB h1
    have hT : ¬ TableMem s'.tb p := by
      rintro (hT | ⟨x, hx, b', hb', hin⟩)
      · exact hR (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          (.inl hT))))))))))))
      · cases hs : s.tb with
        | some y =>
          have e : s'.tb = s.tb := h.table (by rw [hs]; rfl)
          exact hR (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
            (.inr ⟨x, by rw [← e]; exact hx, b', hb', hin⟩))))))))))))
        | none =>
          refine hnew b' (List.mem_append_left _ (List.mem_append_right _ ?_)) hin
          rw [hs, hx]
          exact hb'
    have hBl : ¬ InRegions s'.blocks p := fun ⟨b', hb', hin⟩ ↦
      hnew b' (List.mem_append_left _ (List.mem_append_left _ hb')) hin
    refine ⟨hT, hBl, h.frame.2.2.2.1 p fun h' ↦ ?_⟩
    rcases h' with h1 | (h1 | h1 | h1) | h1 | h1
    · exact ho h1
    · exact hF h1
    · exact hT h1
    · exact hst h1
    · exact hB h1
    · exact not_isNone_of_isSome hm h1
  refine ⟨⟨hb.1, fun p hp ↦ ?_⟩, fun p hp ↦ (key p hp).2.2⟩
  obtain ⟨hm, ho, hR, hreg, hc, hst⟩ := hb.2 p hp
  obtain ⟨hT, hBl, -⟩ := key p hp
  have hF : ¬ InRegions c.fixedRegs p := fun h' ↦
    hreg (inRegions_mono (fun r hr ↦ List.mem_append_left _ hr) h')
  refine ⟨h.frame.1 p hm, fun h1 ↦ ?_, fun hq ↦ ?_, fun ⟨r, hr, hin⟩ ↦ ?_, hc, hst⟩
  · rcases h.frame.2.2.2.2.1 p h1 with h2 | h2 | h2
    · exact ho h2
    · exact not_isNone_of_isSome hm h2
    · exact hreg (inRegions_mono (fun r hr ↦ List.mem_append_right _ hr) h2)
  · rcases hq with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact hR (.inl h1)
    · exact hR (.inr (.inl h1))
    · exact hR (.inr (.inr (.inl h1)))
    · exact hR (.inr (.inr (.inr (.inl h1))))
    · exact hR (.inr (.inr (.inr (.inr (.inl h1)))))
    · exact hR (.inr (.inr (.inr (.inr (.inr (.inl h1))))))
    · exact hBl h1
    · rcases hon'.held.links_split (.inl h1) with ⟨hm0, hin⟩ | h2
      · obtain ⟨hm0', hc'⟩ := h.mask hm0
        exact hR (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          (by rw [hm0', Nat.zero_add, ← hc']; exact hin)))))))))
      · exact hBl h2
    · rcases hon'.held.links_split (.inr h1) with ⟨hm0, hin⟩ | h2
      · obtain ⟨hm0', hc'⟩ := h.mask hm0
        exact hR (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          (by rw [hm0', Nat.zero_add, ← hc']; exact hin)))))))))
      · exact hBl h2
    · exact hR (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h1))))))))))
    · exact hT h1
    · exact hR (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl h1))))))))))))
    · exact hR (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr h1))))))))))))
  · rcases List.mem_append.1 hr with hr | hr
    · exact hF ⟨r, hr, hin⟩
    · exact hBl ⟨r, hr, hin⟩

/-- **A fresh byte is apart from what the loop holds**: a byte the runtime owns or unmapped, at a
state the loop holds, is none `Held` reads, in none of the loop's regions or the constants, off the
callees' stack. -/
theorem On.fresh_off {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    (hf : s.σ.own p ∨ (m.dmem.get? p).isNone) :
    ¬ HeldReads c s p ∧ ¬ InRegions (s.regions c) p ∧ ¬ InRegions constRegs p ∧
      ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := by
  have H := h.held
  have no : ∀ q, (m.dmem.get? q).isSome → ¬ s.σ.own q → ¬ (s.σ.own q ∨ (m.dmem.get? q).isNone) :=
    fun q h1 h2 h3 ↦ h3.elim h2 (not_isNone_of_isSome h1)
  refine ⟨fun hR ↦ ?_, fun ⟨r, hr, hp⟩ ↦ ?_, fun ⟨q, hq, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨h1, h2, -⟩ := h.heldReads_safe hR
    exact no p h1 h2 hf
  · have hm : (m.dmem.get? p).isSome := by
      rcases List.mem_append.1 hr with hr' | hr'
      · exact mapped_byte (H.mapped r hr') hp
      · exact mapped_byte (H.live r hr').2.1 hp
    exact no p hm (H.notOwned p ⟨r, hr, hp⟩) hf
  · have f := (h.constFacts q hq).2.2.1 p hp
    exact no p f.1 f.2 hf
  · have hsc : scratch m (c.S + 8) p := by unfold scratch; rw [h.rsp]; exact hp
    have hm : (m.dmem.get? p).isSome := by
      have hmS := h.rt.1.2.2
      unfold scratch at hsc
      obtain ⟨i, hi, rfl⟩ := inRange_byte hsc
      exact hmS i (by omega)
    exact no p hm (h.rt.2.2.2.1 p (by
      unfold scratchRet; unfold scratch at hsc; exact inRange_mono (by omega) hsc)) hf

/-- The block `malloc` hands out, none if it failed. -/
def allocBlocks (p : BitVec 64) (n : Nat) : List Region := if p = 0 then [] else [(p, n)]

/-- **`malloc(n)` from the loop, the state exact** (`On.of_swap`: nothing swapped, the block handed
out fresh): from the loop's state `s` at `m`, the handler's spills to the call `m1` (RSP `R - 8`),
`malloc` returns (RSP `R`) with RAX the block or null: the loop holds `s` with the runtime at the
callee's `σ'`, `TABLE` as it was, the handler's locals kept. -/
theorem On.of_alloc {L : Nat} {m m1 m' : MachineData} (h : On c s L m) (hsl : SpillLeaf c s m m1)
    (hrsp : rspOf m1 = c.R - 8#64) {σ' : RtState} {n : Nat} {al : BitVec 64 → Prop}
    (hal : Allocated c.rt c.S s.σ σ' m1 m' (reg m' .rax) n al) (hdf : m'.df = false)
    (hrsp' : rspOf m' = c.R) :
    On c { s with σ := σ' } L m' ∧ KeepsLocals c false m m' ∧
      ∀ b ∈ allocBlocks (reg m' .rax) n, Handed c.S s.σ σ' (fun _ ↦ False) m1 m' b.1 b.2 := by
  obtain ⟨hpost, hcase⟩ := hal
  obtain ⟨W', F1, hW'⟩ := h.spill_frame (ProverX64V3Clmul.KeccakGkr.Frame.refl
    (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl
  have hnil : ∀ {r : Region}, r ∉ ([] : List Region) := fun hr ↦ absurd hr List.not_mem_nil
  have F : Frame c.rt s.σ σ' (fun p ↦ W' p ∨ scratch m1 c.S p) (InRegions ([] ++ [])) m m' :=
    (F1.trans (Frame.of_post hpost)).mono (fun _ hp ↦ hp) fun p hp ↦
      hp.elim False.elim False.elim
  have key : LiveSwap s.σ σ' ([] ++ []) ([] ++ allocBlocks (reg m' .rax) n) ∧
      ∀ b ∈ allocBlocks (reg m' .rax) n, Handed c.S s.σ σ' (fun _ ↦ False) m1 m' b.1 b.2 := by
    unfold allocBlocks
    by_cases h0 : reg m' .rax = 0
    · simp only [h0, ↓reduceIte]
      rcases hcase with ⟨-, hl⟩ | ⟨hne, -⟩
      · exact ⟨fun b ↦ by rw [hl]; simp, by simp⟩
      · exact absurd h0 hne
    · simp only [h0, ↓reduceIte]
      rcases hcase with ⟨h0', -⟩ | ⟨-, hd, -, hl⟩
      · exact absurd h0' h0
      · refine ⟨fun b ↦ by rw [hl]; simp [or_comm], fun b hb ↦ ?_⟩
        rw [List.mem_singleton.1 hb]; exact hd
  obtain ⟨hon, hkeep⟩ := h.of_swap (X := fun _ ↦ False) (Ob := []) (N := []) (KB := s.blocks)
    (T := []) (es' := s.es) (ks' := s.ks) (rh' := s.rh) (hk' := s.hk) F
    (fun p hp ↦ hp.elim (fun hp ↦ .inr (.inl (hW' p hp))) fun hp ↦ .inl (scratch_callee' hrsp hp))
    (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun p hp ↦ (hp.elim id fun ⟨_, hr, _⟩ ↦ hnil hr).elim)
    (fun ag ↦ let H' := h.held.of_agree F.1 fun p hp ↦ ag p hp id fun ⟨_, hr, _⟩ ↦ hnil hr
      ⟨H'.rows, H'.lanes, H'.held⟩)
    hrsp' hdf (by rw [List.nil_append]) (by rw [List.nil_append]; exact List.Perm.refl _) key.1
    (fun _ hr ↦ absurd hr hnil) (fun _ hr ↦ absurd hr hnil) List.Pairwise.nil
    (fun _ hr ↦ absurd hr hnil) tempOff_nil (fun _ hr ↦ absurd hr hnil)
    fun b hb i hi ↦ by
      rcases ((key.2 b hb).2.2 i hi).1 with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (isNone_of_kept hsl.1 h1))
      · exact h1.elim
  exact ⟨hon, hkeep, key.2⟩

/-- **`malloc`'s step**: from the loop's state `s` at `m` to the call's return, a `Step` handing
out the block (none if null). -/
theorem Step.of_alloc {L : Nat} {m m1 m' : MachineData} (h : On c s L m) (hsl : SpillLeaf c s m m1)
    (hrsp : rspOf m1 = c.R - 8#64) {σ' : RtState} {n : Nat} {al : BitVec 64 → Prop}
    (hal : Allocated c.rt c.S s.σ σ' m1 m' (reg m' .rax) n al) :
    Step c s { s with σ := σ' } (allocBlocks (reg m' .rax) n) m m' := by
  have H := h.held
  obtain ⟨hpost, hcase⟩ := hal
  obtain ⟨W', F1, hW'⟩ := h.spill_frame (ProverX64V3Clmul.KeccakGkr.Frame.refl
    (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl
  have F := F1.trans (Frame.of_post hpost)
  have hla' := F.2.2.1
  have hE : (∀ b, b ∈ σ'.live ↔ b ∈ s.σ.live ∨ b ∈ allocBlocks (reg m' .rax) n) ∧
      ∀ b ∈ allocBlocks (reg m' .rax) n, Handed c.S s.σ σ' (fun _ ↦ False) m1 m' b.1 b.2 := by
    unfold allocBlocks
    by_cases h0 : reg m' .rax = 0
    · simp only [h0, ↓reduceIte]
      rcases hcase with ⟨-, hl⟩ | ⟨hne, -⟩
      · exact ⟨fun b ↦ by rw [hl]; simp, by simp⟩
      · exact absurd h0 hne
    · simp only [h0, ↓reduceIte]
      rcases hcase with ⟨h0', -⟩ | ⟨-, hd, -, hl⟩
      · exact absurd h0' h0
      · refine ⟨fun b ↦ by rw [hl]; simp [or_comm], fun b hb ↦ ?_⟩
        rw [List.mem_singleton.1 hb]; exact hd
  have htn : tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  refine ⟨F.mono (fun p hp ↦ ?_) (fun p hp ↦ hp.elim False.elim False.elim), fun b ↦ ?_,
    fun b hb ↦ ?_, fun _ ↦ rfl, ⟨rfl, rfl, rfl, rfl⟩, fun h ↦ ⟨h, rfl⟩⟩
  · rcases hp with hp | hp
    · exact .inl ⟨_, List.mem_cons_self, (hW' p hp).1⟩
    · exact .inr (.inr (scratch_callee' hrsp hp))
  · simp only [htn, List.append_nil, List.mem_append]
    rw [hE.1 b]
    constructor
    · rintro (hl | hb)
      · by_cases hbs : b ∈ s.blocks
        · exact .inr (.inl hbs)
        · exact .inl ⟨hl, hbs⟩
      · exact .inr (.inr hb)
    · rintro (⟨hl, -⟩ | hb | hb)
      · exact .inl hl
      · exact .inl (H.live b hb).1
      · exact .inr hb
  · simp only [htn, List.append_nil, List.mem_append] at hb
    rcases hb with hb | hb
    · exact .inl hb
    · obtain ⟨hmap, hnw, hby⟩ := hE.2 b hb
      refine .inr ⟨hmap, hnw, fun i hi ↦ ?_⟩
      have hf : s.σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := by
        rcases (hby i hi).1 with h1 | h1 | h1
        · exact .inl h1
        · exact .inr (isNone_of_kept hsl.1 h1)
        · exact h1.elim
      refine ⟨hf.elim .inl (fun h1 ↦ .inr (.inl h1)), (hby i hi).2.1, fun hsc ↦ ?_⟩
      have hm : (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome := by
        have hmS := h.rt.1.2.2
        have hsc' := hsc
        unfold scratchRet at hsc'
        obtain ⟨j, hj, e⟩ := inRange_byte hsc'
        rw [e]
        exact hmS j (by omega)
      exact hf.elim (h.rt.2.2.2.1 _ hsc) (not_isNone_of_isSome hm)

/-- **`malloc`'s block is a temporary block** of the loop after the call. -/
theorem TempSafe.of_alloc {L : Nat} {m m1 m' : MachineData} (h : On c s L m)
    (hsl : SpillLeaf c s m m1) {σ' : RtState} {b : Region} (hpos : 0 < b.2)
    (hd : Handed c.S s.σ σ' (fun _ ↦ False) m1 m' b.1 b.2) :
    TempSafe c { s with σ := σ' } m' b := by
  refine ⟨hpos, fun p hp ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := inRange_byte hp
  have hf : s.σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := by
    rcases (hd.2.2 i hi).1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (isNone_of_kept hsl.1 h1)
    · exact h1.elim
  obtain ⟨h1, h2, h3, h4⟩ := h.fresh_off hf
  exact ⟨hd.1 i hi, (hd.2.2 i hi).2.1, h1, h2, h3, h4⟩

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
#guard_axioms TempSafe.tempOff
#guard_axioms TempSafe.of_step
#guard_axioms On.fresh_off
#guard_axioms On.of_alloc
#guard_axioms Step.of_alloc
#guard_axioms TempSafe.of_alloc

end ProverX64V3Clmul.Execute.WalkMem
