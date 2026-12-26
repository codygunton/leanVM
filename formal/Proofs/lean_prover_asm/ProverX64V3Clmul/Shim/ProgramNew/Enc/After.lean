module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.CallPre

/-!
# The runtime after a call of the encode loop

`rtIn_after`: `RtIn` across a call that keeps the live blocks, whose new live blocks are `TABLES`'
buffers handed out during the call, and which keeps `TABLES`' buffers (`TabPost`'s calls, `g_pow`
and `TABLES`' initializer). `words_after`: the stacked
words across a call whose memory changes only in the runtime's memory, the scratch stack, `TABLES`
and what was not data memory.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {σ0 σ σ' : RtState} {m0 d1 d2 : MachineData}
  {nb : List HeapBlock}

/-- **`RtIn` after a call** from `d1` (the runtime at `σ`) to `d2` (at `σ'`): the runtime's state
at `d2`, owning only what it owned or what was not data memory at the call; every live block kept;
the new ones `TABLES`' buffers, handed out of the runtime's memory or of memory that was not data
memory at the call; `TABLES`' buffers at the call still its buffers; the hole as at the entry. -/
theorem rtIn_after (hk : Kept m0.dmem d1.dmem) (hdf : d2.df = false)
    (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d1)
    (hkl : KeepsLive σ0 σ) (hnl : NewLiveIn σ0 σ d1.dmem nb) (how : Owned σ0 m0 σ nb)
    (hnf : NewFrom σ0 m0 σ)
    (hinv : rt.Inv σ' d2.dmem) (hla : LiveApart σ' d2.dmem) (hgs : GotSlots σ' d2.dmem)
    (hthr : SameThreads σ σ')
    (hown : ∀ p, σ'.own p → σ.own p ∨ (d1.dmem.get? p).isNone)
    (hkl' : KeepsLive σ σ')
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → b ∈ gPowBlocks d2.dmem ∧ ∀ i < b.2,
      σ.own (b.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone)
    (htab' : GPowTablesAt σ' d2.dmem) (hgb : ∀ b ∈ gPowBlocks d1.dmem, b ∈ gPowBlocks d2.dmem)
    (hnt' : ∀ b ∈ nb, b ∉ gPowBlocks d2.dmem) (htf' : TabFrom σ0 m0 d2.dmem)
    (hhk' : HoleKept m0 d2) :
    RtIn rt σ0 m0 nb d2 := by
  have hunm : ∀ p, (d1.dmem.get? p).isNone → Unm m0 p := fun p h => by
    unfold Unm
    cases h0 : m0.dmem.get? p with
    | none => rfl
    | some _ =>
      have := hk p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hprov : ∀ p, σ.own p ∨ (d1.dmem.get? p).isNone → σ0.own p ∨ Unm m0 p := fun p h =>
    h.elim (hrt.2.2 p) fun h => .inr (hunm p h)
  refine ⟨hdf, σ', ⟨hinv, ⟨hla, hgs, hthr.1.trans hrt.threads.1, hthr.2.trans hrt.threads.2⟩, fun a ha => hprov a (hown a ha)⟩, htab',
    fun b hb => hkl' b (hkl b hb), fun b hb hb0 => ?_, ⟨how.1, fun b hb => ?_⟩, fun b hb hb0 => ?_,
    hnt', htf', hhk'⟩
  · by_cases hs : b ∈ σ.live
    · exact (hnl b hs hb0).imp id (hgb b)
    · exact .inr (hnew b hb hs).1
  · obtain ⟨hpos, hlive, hp⟩ := how.2 b hb
    exact ⟨hpos, hkl' b hlive, hp⟩
  · by_cases hs : b ∈ σ.live
    · exact hnf b hs hb0
    · exact fun i hi => hprov _ ((hnew b hb hs).2 i hi)

omit [Kraken.Labels] in
/-- **The stacked words across a call** whose memory changes only in the runtime's memory at the
call, the scratch stack, `TABLES` and what was not data memory, the stacked buffer a live block
none of whose bytes is any of them. -/
theorem words_after {Sc : Nat} {σ : RtState} {d1 d2 : MachineData} {G : BitVec 64 → Prop}
    (hso : SameOutside d1.dmem d2.dmem
      (fun p ↦ σ.own p ∨ scratch d1 Sc p ∨ G p ∨ (d1.dmem.get? p).isNone))
    {p : BitVec 64} {n : Nat} (hla : LiveApart σ d1.dmem) (hb : (p, n) ∈ σ.live)
    (hsc : ∀ i < n, ¬scratch d1 Sc (p + BitVec.ofNat 64 i)) (hG : ∀ i < n, ¬G (p + BitVec.ofNat 64 i))
    {ws : List Nat} (hl : 8 * ws.length ≤ n) (h : WordsAt d1.dmem p.toNat ws) :
    WordsAt d2.dmem p.toNat ws :=
  wordsAt_keep h hl fun i hi => hso _ fun hx => by
    rcases hx with hx | hx | hx | hx
    · exact hla.1 _ hb i hi hx
    · exact hsc i hi hx
    · exact hG i hi hx
    · have := (hla.2.2 _ hb).1 i hi
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
