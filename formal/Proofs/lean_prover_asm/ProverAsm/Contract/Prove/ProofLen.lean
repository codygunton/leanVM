module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# The proof's length at a transcript call (B2.7)

Every call on the `ProverState` that appends `nb` bytes to the proof (`add_root` 32, `add_scalar` 24, `send` 24,
`grind` 24, `into_proof` the openings' bytes) asks `2 * (proof.length + nb) ≤ 2 ^ 63` (`PsCallPre`'s bound in the
allocation-failure-only form: `Layout::array`'s `isize::MAX`, else `CapacityOverflow`, an internal panic). The one
fact every caller discharges it from is a bound on the proof's length: `ProofLenOk proof`, the proof below `2 ^ 61`
bytes, with the call's bytes below `2 ^ 61` (`ProofLenOk.call`). The transcript of `prove_execution` stays far below
it: its length is a constant times the sizes, which `layout_of` bounds (rows at most `2 ^ 30`).
-/

namespace ProverAsm.Contract.Prove

@[expose] public section

/-- **The proof's length bound** at a call on the `ProverState`: below `2 ^ 61` bytes. -/
def ProofLenOk (proof : List UInt8) : Prop := proof.length ≤ 2 ^ 61

/-- **`PsCallPre`'s bound** from `ProofLenOk`, the call appending `nb ≤ 2 ^ 61` bytes. -/
theorem ProofLenOk.call {proof : List UInt8} (h : ProofLenOk proof) {nb : Nat} (hnb : nb ≤ 2 ^ 61) :
    2 * (proof.length + nb) ≤ 2 ^ 63 := by
  unfold ProofLenOk at h
  omega

/-- After a call that appended `nb` bytes, the proof is still below the bound if the sum is. -/
theorem ProofLenOk.append {proof : List UInt8} {bs : List UInt8} (h : proof.length + bs.length ≤ 2 ^ 61) :
    ProofLenOk (proof ++ bs) := by
  unfold ProofLenOk
  rw [List.length_append]
  exact h

end

end ProverAsm.Contract.Prove
