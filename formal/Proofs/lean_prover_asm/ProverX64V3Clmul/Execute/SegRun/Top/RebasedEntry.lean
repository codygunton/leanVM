module

public import ProverX64V3Clmul.Execute.SegRun.Top.Rebase
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
import ProverAsm.Heavy

/-!
# No `SegRunPre` of a call that set the pool up (x86-64)

Where `segments::run` sets the pool up itself, the proofs go on with the rebased call (`Ctx.rebase`): the pool's new blocks are live in its first runtime state, but its memory is still the
entry's, where the bytes of these blocks were the allocator's or unmapped. `SegRunPre` forbids that. So a statement on a later cut of the call (the workers' join, `finish`) with the entry's
`SegRunPre` as a premise says nothing about such a run. The parts that stay true are `EntryPre`, `Layout` and `EntryHeld`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)

public section

/-- **`SegRunPre` is false of the rebased call**, if one of the pool's new blocks is not empty and its first byte was the runtime's, or unmapped, at the entry. -/
theorem not_segRunPre_rebase [Host] {c : Ctx} {σ1 : RtState} {pn : List Region} {b : Region} (hb : b ∈ pn) (h0 : 0 < b.2)
    (hf : c.σ0.own b.1 ∨ c.m0.dmem.get? b.1 = none) :
    let c1 := c.rebase σ1 pn
    ¬ SegRunPre c1.K c1.E c1.rt c1.S c1.σ0 c1.plan c1.prog c1.threads c1.x0 c1.es0 c1.bl0 c1.tb0 c1.m0 := by
  intro c1 h
  have ha : LiveApart c1.σ0 c1.m0.dmem := h.rt.2.2.1
  have hl : b ∈ c1.σ0.live := List.mem_append_right _ hb
  have h1 := ha.1 b hl 0 h0
  have h2 : (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 0)).isSome := (ha.2.2 b hl).1 0 h0
  rw [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _] at h1 h2
  rcases hf with hf | hf
  · exact h1 (.inl hf)
  · rw [hf] at h2
    exact absurd h2 (by decide)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.not_segRunPre_rebase
