module

public import ProverAsm.Whir.Rec.Zero.States
public import ProverAsm.Witness.WhirPre

/-!
# `BasisTaken` holds of a state

`basis_taken`: the example state of `Witness/WhirPre.lean` gives the recursive prover the blocks of its basis, as `BasisTaken` asks beside `RecEntry`.
-/

namespace ProverAsm.Whir.Rec.Zero

open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Contract.Whir ProverAsm.Statement.Whir
open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir.X64
open ProverAsm.Witness.WhirPre

public section

set_option maxRecDepth 20000 in
theorem basis_blocks : blkAt mR.dmem ra.basis 24 = [(aA, 294912)] ∧ termsBlocks mR.dmem (off ra.basis 24) = [(aLook, 795648), (aNib, 196608), (aHigh, 24), (aRings, 120), (aRep, 1)] := by
  have a0 : wordOf mR.dmem (ra.basis) 8 = 12288 := (wordOf_hold 9 (by decide) 0 (by decide) (by decide)).trans (by decide)
  have a1 : wordOf mR.dmem (off ra.basis 8) 8 = 0x900000 := (wordOf_hold 9 (by decide) 1 (by decide) (by decide)).trans (by decide)
  have t0 : wordOf mR.dmem (off ra.basis 24) 8 = 0 := (wordOf_hold 13 (by decide) 0 (by decide) (by decide)).trans (by decide)
  have t1 : wordOf mR.dmem (off (off ra.basis 24) 24) 8 = 0 := (wordOf_hold 13 (by decide) 3 (by decide) (by decide)).trans (by decide)
  have t2 : wordOf mR.dmem (off (off ra.basis 24) 48) 8 = 0 := (wordOf_hold 13 (by decide) 6 (by decide) (by decide)).trans (by decide)
  have t3 : wordOf mR.dmem (off (off (off ra.basis 24) 48) 16) 8 = 0 := (wordOf_hold 13 (by decide) 8 (by decide) (by decide)).trans (by decide)
  have t4 : wordOf mR.dmem (off (off ra.basis 24) 72) 8 = 1 := (wordOf_hold 13 (by decide) 9 (by decide) (by decide)).trans (by decide)
  have t5 : wordOf mR.dmem (off (off (off ra.basis 24) 72) 8) 8 = 0xB50000 := (wordOf_hold 13 (by decide) 10 (by decide) (by decide)).trans (by decide)
  have t6 : wordOf mR.dmem (off (off (off ra.basis 24) 72) 16) 8 = 1 := (wordOf_hold 13 (by decide) 11 (by decide) (by decide)).trans (by decide)
  have t7 : wordOf mR.dmem (off (off ra.basis 24) 96) 8 = 1 := (wordOf_hold 13 (by decide) 12 (by decide) (by decide)).trans (by decide)
  have t8 : wordOf mR.dmem (off (off (off ra.basis 24) 96) 8) 8 = 0xB60000 := (wordOf_hold 13 (by decide) 13 (by decide) (by decide)).trans (by decide)
  have r0 : wordOf mR.dmem (aRings) 8 = 128 := (wordOf_hold 23 (by decide) 0 (by decide) (by decide)).trans (by decide)
  have r1 : wordOf mR.dmem (off aRings 8) 8 = 0xA00000 := (wordOf_hold 23 (by decide) 1 (by decide) (by decide)).trans (by decide)
  have r2 : wordOf mR.dmem (off aRings 24) 8 = 3072 := (wordOf_hold 23 (by decide) 3 (by decide) (by decide)).trans (by decide)
  have r3 : wordOf mR.dmem (off (off aRings 24) 8) 8 = 0xB00000 := (wordOf_hold 23 (by decide) 4 (by decide) (by decide)).trans (by decide)
  have r4 : wordOf mR.dmem (off aRings 56) 8 = 1 := (wordOf_hold 23 (by decide) 7 (by decide) (by decide)).trans (by decide)
  have r5 : wordOf mR.dmem (off (off aRings 56) 8) 8 = 0xB40000 := (wordOf_hold 23 (by decide) 8 (by decide) (by decide)).trans (by decide)
  have r6 : wordOf mR.dmem (off aRings 80) 8 = 0 := (wordOf_hold 23 (by decide) 10 (by decide) (by decide)).trans (by decide)
  have e : off (BitVec.ofNat 64 0xB50000) (120 * 0) = aRings := by decide
  refine ⟨by unfold blkAt; rw [a0, a1]; decide, ?_⟩
  unfold termsBlocks eachBlocks
  rw [t3, t5, t6]
  simp only [List.range_zero, List.flatMap_nil, List.range_one, List.flatMap_cons, List.append_nil, e]
  unfold ringBlocks foldBlocks blkAt
  rw [t0, t1, t2, t4, t5, t7, t8, r0, r1, r2, r3, r4, r5, r6]
  decide

/-- **The premise beside `RecEntry` holds of a state.** -/
theorem basis_taken : BasisTaken ra mR.dmem := by
  obtain ⟨h1, h2⟩ := basis_blocks
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    decide
  · unfold stayBlocks
    rw [h1, h2, rec_taken]
    decide

#guard_axioms basis_taken

end

end ProverAsm.Whir.Rec.Zero
