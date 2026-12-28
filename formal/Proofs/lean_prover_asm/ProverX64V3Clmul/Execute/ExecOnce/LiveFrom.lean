module

public import ProverAsm.Runtime.X64.CallR
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# The live blocks that a call leaves (x86-64)

`LiveFrom`: after a call that takes the blocks `bl0` and names the blocks `nb`, each other old block is live, each named block is live, and
a live block that was not live at the entry has only bytes that the runtime could hand out there. This is what
`SharedStep.keeps` and `SharedStep.live` say of `execute_once`. It does not say that there is no other new block: a pool set up in the call
has some, and so has a call that leaks.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **The live blocks from the entry** `m0`, the runtime at `σ0`, to `σ`: the blocks `bl0` given back at most, the blocks `nb` live, each new
block of bytes that were the runtime's, unmapped or `bl0`'s at the entry. -/
structure LiveFrom (σ0 σ : RtState) (m0 : MachineData) (bl0 nb : List Region) : Prop where
  keeps : ∀ b ∈ σ0.live, b ∉ bl0 → b ∈ σ.live
  named : ∀ b ∈ nb, b ∈ σ.live
  live : ∀ b ∈ σ.live, b ∈ σ0.live ∨ ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨
    (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions bl0 (b.1 + BitVec.ofNat 64 i)

end

public section

variable {σ0 σ σ' : RtState} {m0 : MachineData} {bl0 nb nb' fr : List Region}

/-- **After one more step**, `σ` to `σ'`, which gives back at most the blocks `fr`, none of them an old block that the call does not take. -/
theorem LiveFrom.step (h : LiveFrom σ0 σ m0 bl0 nb) (hk : ∀ b ∈ σ.live, b ∉ fr → b ∈ σ'.live)
    (hf : ∀ b ∈ fr, b ∈ σ0.live → b ∈ bl0) (hn : ∀ b ∈ nb', b ∈ σ'.live)
    (hs : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨
      (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions bl0 (b.1 + BitVec.ofNat 64 i)) :
    LiveFrom σ0 σ' m0 bl0 nb' where
  keeps b hb hn' := hk b (h.keeps b hb hn') fun hx ↦ hn' (hf b hx hb)
  named := hn
  live b hb := by
    by_cases hl : b ∈ σ.live
    · exact h.live b hl
    · exact .inr (hs b hb hl)

/-- The named blocks up to their order, or fewer of them. -/
theorem LiveFrom.sub (h : LiveFrom σ0 σ m0 bl0 nb) (hn : ∀ b ∈ nb', b ∈ nb) : LiveFrom σ0 σ m0 bl0 nb' :=
  ⟨h.keeps, fun b hb ↦ h.named b (hn b hb), h.live⟩

/-- **A byte that no block could be made of** is only in blocks that were live at the entry, none of them given back. -/
theorem LiveFrom.old (h : LiveFrom σ0 σ m0 bl0 nb) {b : Region} (hb : b ∈ σ.live) {q : BitVec 64} (hin : InRange b.1 b.2 q)
    (h1 : ¬ σ0.own q) (h2 : (m0.dmem.get? q).isSome) (h3 : ¬ InRegions bl0 q) : b ∈ σ0.live ∧ b ∉ bl0 := by
  refine ⟨(h.live b hb).resolve_right fun hs ↦ ?_, fun hb0 ↦ h3 ⟨b, hb0, hin⟩⟩
  have hs := hs (q - b.1).toNat hin
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hs
  rcases hs with hs | hs | hs
  · exact h1 hs
  · rw [Option.isNone_iff_eq_none.mp hs] at h2
    cases h2
  · exact h3 hs

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.LiveFrom.step
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.LiveFrom.sub
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.LiveFrom.old
