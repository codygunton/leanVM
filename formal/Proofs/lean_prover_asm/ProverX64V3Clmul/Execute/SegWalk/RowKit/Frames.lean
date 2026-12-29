module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushStep
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump

/-!
# A row's push (x86-64): frames and the machine under another runtime

- `Frame.absorb`, `Frame.giftW`: writes and gifts a frame need not name;
- `SegHeld.of_rt'`: the machine held under a runtime that keeps its blocks live and owns no new
  byte of its footprint.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

/-! ## Frames -/

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W X G G' : BitVec 64 → Prop}
  {m m' : MachineData}

/-- Writes `X` that are writes, gifts, the runtime's or unmapped need not be named. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Frame.absorb (hf : Frame rt σ σ' (fun p ↦ W p ∨ X p) G m m')
    (h : ∀ p, X p → W p ∨ G p ∨ σ.own p ∨ (m.dmem.get? p).isNone) : Frame rt σ σ' W G m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, ho, hgs⟩
  rcases h' with h' | (h' | h') | h' | h'
  · exact .inl h'
  · exact .inr (.inl h')
  · rcases h p h' with h'' | h'' | h'' | h''
    · exact .inr (.inl h'')
    · exact .inr (.inr (.inl h''))
    · exact .inl h''
    · exact .inr (.inr (.inr h''))
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr h'))

/-- Gifts `G'` that are writes and that the runtime does not take need not be named. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Frame.giftW (hf : Frame rt σ σ' W (fun p ↦ G p ∨ G' p) m m') (hk : Kept m.dmem m'.dmem)
    (hw : ∀ p, G' p → W p) (ho : ∀ p, σ'.own p → G' p → G p ∨ σ.own p ∨ (m.dmem.get? p).isNone) :
    Frame rt σ σ' W G m m' := by
  obtain ⟨-, hinv, hla, hs, ho', hgs⟩ := hf
  refine ⟨fun p _ ↦ hk p, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h' with h' | h' | (h' | h') | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inl (hw p h'))
    · exact .inr (.inr (.inr h'))
  · rcases ho' p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · rcases ho p hp h with h | h | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)

end

/-! ## The machine under another runtime -/

public section

variable [Kraken.Labels] {σ σ' : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The machine under a runtime that keeps its blocks live** (the tables', the g-power table's,
`TABLE`'s) and owns no byte of its footprint it did not own. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.of_rt' (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hlive : ∀ b ∈ σ.live, (b ∈ h.blocks ∨ b ∈ gh.blocks s.mem.g ∨
      ∃ x, tb = some x ∧ b ∈ x.blocks babyTable) → b ∈ σ'.live)
    (hown : ∀ p, Foot sa h s pg pgt ga n gh tb p → σ'.own p → σ.own p) :
    SegHeld σ' d sa h s pg pgt ga n gh tb := by
  have ht : DlogTableAt σ' d tb := by
    have hno : NotOwned σ' [(addrOf tableLabel, tableBytes)] := fun p ⟨q, hq, hin⟩ ho ↦ by
      rw [List.mem_singleton.1 hq] at hin
      exact H.table.2.2.1 p ⟨_, List.mem_singleton_self _, hin⟩
        (hown p (.inr (.inl (.inl hin))) ho)
    have T := H.table
    cases htb : tb with
    | none => rw [htb] at T; exact ⟨T.1, T.2.1, hno, T.2.2.2.1, T.2.2.2.2⟩
    | some x =>
      rw [htb] at T
      obtain ⟨hm, hnw, -, hgot, hw, hg, hw2, hbl, hdj, hco⟩ := T
      exact ⟨hm, hnw, hno, hgot, hw, hg, hw2,
        fun b hb ↦ ⟨hlive _ (hbl b hb).1 (.inr (.inr ⟨x, htb, hb⟩)), (hbl b hb).2⟩, hdj, hco⟩
  exact { H with
    live := fun b hb ↦ ⟨hlive _ (H.live b hb).1 (.inl hb), (H.live b hb).2⟩
    gLive := fun b hb ↦ ⟨hlive _ (H.gLive b hb).1 (.inr (.inl hb)), (H.gLive b hb).2⟩
    table := ht
    notOwned := fun p hp ho ↦ H.notOwned p hp (hown p (.inl hp) ho)
    empty := fun c hc ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := H.empty c hc
      refine ⟨h1, h2, fun p ⟨q, hq, hin⟩ ho ↦ ?_, h4⟩
      rw [List.mem_singleton.1 hq] at hin
      exact h3 p ⟨_, List.mem_singleton_self _, hin⟩ (hown p (.inr (.inr ⟨c, hc, hin⟩)) ho) }

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
