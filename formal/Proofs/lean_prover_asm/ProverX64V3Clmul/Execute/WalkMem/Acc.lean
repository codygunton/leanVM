module

public import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Execute.WalkMem.Handler

/-!
# `walk::<Mem>`'s run since its entry

`Acc c a s eb m`: what the walk did from its entry (`c.m0`, the start `a`) to the loop's state `s`
at `m`, the error's blocks `eb` handed out: `TABLE` at the entry in the start's state; memory changed only in the regions the loop writes
(`Ctx.fixedRegs`), `TABLE`'s memory and the callees' stack, besides the start's blocks; the runtime owns only what it
owned, what was unmapped and the start's blocks; the start's live blocks swapped for the loop's,
the error's and `TABLE`'s new ones; each block it holds was the start's, or its bytes were the
runtime's, unmapped or the start's blocks', off the walk's stack (`Origin`); none of the error's
blocks one of `TABLE`'s new ones.

`Acc.step`: a handler's or a piece's `Step` from a state the loop holds extends it.
`Acc.handed`: at the end, each block the walk holds is the start's or handed out (`Handed`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Mem Run)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (Frame isNone_of_kept not_isNone_of_isSome apart_of_pairwise
  not_inRange_of_apart')

open ProverX64V3Clmul.Execute.SegWalk (handed_byte tableMem_mono tableStep_trans tableNew_trans
  mem_tableNew inRange_of_lt base_off)

@[expose] public section

/-- **The walk's start**: the runtime's state, the model's state, the steps handed, the live
blocks the objects own, `bounded_dlog`'s table. -/
structure Start where
  σ0 : RtState
  x0 : Mem GPow × Run × Array LeanVM.Semantics.KeccakState
  es0 : List ProverAsm.Model.Trace.Emit
  bl0 : List Region
  tb0 : Option GPowHdr

variable [Host] {c : Ctx} {a : Start} {s s' : LS} {eb : List Region} {m m' : MachineData}

/-- **A frame whose gifts were the runtime's, unmapped or `G`** is one with the gifts `G`. -/
theorem frame_absorb {rt : Runtime} {σ σ' : RtState} {W G G' : BitVec 64 → Prop}
    (h : Frame rt σ σ' W (fun p ↦ G p ∨ G' p) m m')
    (hG : ∀ p, G' p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) : Frame rt σ σ' W G m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨fun p hp hm ↦ hk p (fun h' ↦ hp ?_) hm, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h' with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · rcases hG p h' with h'' | h'' | h''
      · exact .inl h''
      · exact absurd h'' (not_isNone_of_isSome hm)
      · exact .inr h''
  · rcases h' with h' | h' | (h' | h') | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · rcases hG p h' with h'' | h'' | h''
      · exact .inl h''
      · exact .inr (.inr (.inr h''))
      · exact .inr (.inr (.inl h''))
    · exact .inr (.inr (.inr h'))
  · rcases ho p hp with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
    · exact hG p h'

/-- **A block live at a state of the loop and none of the state's** is none that a step from it hands
out (those were the runtime's, unmapped or that state's blocks'). -/
theorem Step.not_handed {s2 : LS} {L2 : Nat} {m2 m3 : MachineData} (hon2 : On c s2 L2 m2)
    {b : Region} (hbl : b ∈ s2.σ.live) (hb2 : b ∉ s2.blocks) (hpos : 0 < b.2) {σ3 : RtState}
    {S : Nat} (hd : Handed S s2.σ σ3 (InRegions s2.blocks) m2 m3 b.1 b.2) : False := by
  have hla := hon2.rt.2.2.1
  have h0 : InRange b.1 b.2 b.1 := by
    show (b.1 - b.1).toNat < b.2
    rw [BitVec.sub_self]; exact hpos
  rcases (handed_byte hd h0).1 with ho | hu | ⟨c', hc, hin⟩
  · exact hla.1 b hbl 0 hpos (by
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  · have := (hla.2.2 b hbl).1 0 hpos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact not_isNone_of_isSome this hu
  · have hne : b ≠ c' := fun e ↦ hb2 (e ▸ hc)
    have hc1 := hon2.held.live c' hc
    exact not_inRange_of_apart' (hla.2.2 b hbl).2.1 (hla.2.2 c' hc1.1).2.1
      (apart_of_pairwise hla.2.1 hbl hc1.1 hne) h0 hin

end

end ProverX64V3Clmul.Execute.WalkMem
