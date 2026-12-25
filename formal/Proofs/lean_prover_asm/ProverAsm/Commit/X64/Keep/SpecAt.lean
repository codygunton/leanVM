module

public import ProverAsm.Commit.X64.CommitBounds
public import ProverAsm.Commit.X64.Keep.SinkEnv

/-!
# `commit_keeping`'s contract at its stacks

`keep_spec_at`: `keep_spec_of_sink` with every stack a function of the runtime's budget `S0` (`CommitBounds`), and the
jump table the gathered passes' own (`gatheredJt`). No stack bound is a hypothesis.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformFacts ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt

@[expose] public section

section
variable [Host] {rt : Runtime} {S0 : Nat} {cell tb : BitVec 64} {off k : Nat}

/-- **`commit_keeping`'s contract at `commitStack S0`** (`keep_spec_of_sink`), at the starts that meet `CommitEntry`
with the gathered passes' jump table. No stack bound is left. Open: `transform`'s contract (`htr`) and the sink's two
premises (`hnew`, `hoff`). -/
theorem keep_spec_at (hK : KeepPlaced k) {Sw : Nat} (hC : RuntimeContracts rt S0 Sw tb cell off)
    (htr : TransformSpecAt (TransformEntry Host.exe rt (transformStack S0) (absorbStack S0) cell gatheredJt) rt
      (transformStack S0) (absorbStack S0) cell tb off)
    (hnew : AtKeepWins rt (commitStack S0) (absorbStack S0) cell fun W ↦ W.Seg0New Host.exe W.Case)
    (hoff : AtKeepWins rt (commitStack S0) (absorbStack S0) cell SinkWin.StackOffArena) :
    CommitSpecAt (CommitEntry proveCommitLoc gatheredJt cell (commitStack S0)) rt (commitStack S0) cell tb off
      (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673)) proveCommitLoc :=
  keep_spec_of_sink hK hC (by rw [gatheredJt_length]; decide) htr le_rfl
    (by
      have h3 : absorbStack S0 + 160 ≤ Deep.deepSd S0 (absorbStack S0) :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      simp only [TransformFits, transformStack, Deep.deepSt]
      omega) le_rfl hnew hoff

end

end

#guard_axioms keep_spec_at

end ProverAsm.Commit.X64.Keep
