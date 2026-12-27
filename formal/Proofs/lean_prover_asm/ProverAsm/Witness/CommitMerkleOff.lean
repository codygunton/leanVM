module

public import ProverAsm.Witness.CommitMerkle
public import ProverAsm.Contract.Commit.MerkleAdmissibleOff

/-!
# `transform`'s preconditions off the hole hold with the Merkle sink

`transform_preOff_merkle`: `TransformPreOff InHole` at the window of `transform_pre_merkle`, from the sink's code
realized only for the calls whose stacks are off the hole (`SinkStepsRealizedOff InHole`). So the new clauses hold
together: `transform`'s stack is off the hole, the other clauses of `TransformPre` hold at the sink's stack `2 ^ 64`,
and the claims' steps are linearizable.

What stays a hypothesis is the sink's code, as in `transform_pre_merkle`. The model's flags are at `aM` here, below the
hole. A witness for flags in the hole is not here.
-/

@[expose] public section

namespace ProverAsm.Witness.CommitMerkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash XmssAsm.Witness
  ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit
  ProverAsm.Contract.Commit.Merkle ProverAsm.Witness.Commit

/-- The witness's stack is below the hole. -/
theorem sTr_off_hole : ∀ q, scratchRet sTr 0 q → ¬ InHole q := fun q hq hh ↦ by
  have hs : (rspOf sTr - BitVec.ofNat 64 0).toNat + (0 + 8) ≤ 2 ^ 62 := by decide +kernel
  have := ((inRange_iff (by omega)).mp hq).2
  unfold InHole at hh
  omega

/-- **The real Merkle sink's job meets `transform`'s preconditions off the hole**, in a program `exe` whose sink code
realizes the claims' steps for the calls whose stacks are off the hole (`hreal`). -/
theorem transform_preOff_merkle (exe : Executable) (Ss : Nat) (L : DataMem → List (BitVec 64 × Nat))
    (O : List (BitVec 64 × Nat)) (hLa : ∀ d, AlignedWords (L d)) (hOa : AlignedWords O)
    (hreal : SinkStepsRealizedOff InHole exe rt Ss aTr.sink jM JM HM 1 2 aTr.firstRow (aTr.blockLog 1) blkM L O
      (Ctx.mStepsL (cstep cxW pM wBase wUptr 2 0 ArenaM (fun _ ↦ aM)) 0) l0
      (jM.Ready aTr.firstRow aTr.windowRows (aTr.blockLog 1) blkM) (MerkleSame pM ArenaM FreeM)) :
    TransformPreOff InHole exe rt 0 Ss σ 1 0x4000 0x5000 0x6000 scr aTr jM JM HM sTr :=
  ⟨sTr_off_hole, .inr ⟨⟨2 ^ 64, transform_pre_merkle exe (2 ^ 64) L O hLa hOa hreal.noCall⟩,
    merkle_sinkAdmissibleOff (cx := cxW) (a := aM) (first0 := 0) (wt := 2) layoutM
      ⟨by unfold NoWrap; decide, fun i hi ↦ gap_arena (inRange_add (by rw [G0_W] at hi; omega))⟩ rfl
      blockLog_aTr rfl rfl rfl (by decide) (Nat.dvd_zero _) hLa hOa hreal⟩⟩

end ProverAsm.Witness.CommitMerkle

#guard_axioms ProverAsm.Witness.CommitMerkle.transform_preOff_merkle
