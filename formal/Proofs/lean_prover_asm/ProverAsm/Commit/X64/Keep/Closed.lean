module

public import ProverAsm.Commit.X64.Keep.Entry

/-!
# `commit_keeping`'s contract but for the sink's steps

`keep_spec_closed`: `keep_spec_placed` with `transform`'s calls meeting its entry facts (`keep_entry`), at the starts
that meet `CommitEntry`. Open: `KeepRealizedIn`, the Merkle sink's code realizing its claims' steps (its owner is the
sink's side), and `transform`'s contract, taken as a hypothesis (`TransformSpecAt`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformFacts

@[expose] public section

section
variable [Host] {rt : Runtime} {S0 S Sr Ss : Nat} {cell tb : BitVec 64} {off k : Nat}

/-- **`commit_keeping`'s contract from its placements**, at the starts that meet `CommitEntry`, `jt` the jump table of
`transform`'s gathered passes: given the runtime's contracts with `S0` bytes of stack, `transform`'s contract at its
entry facts, and the stacks one inside the other. Open: the realization of the sink's steps (`hreal`). -/
theorem keep_spec_closed (h : KeepPlaced k) {Sw : Nat} (hC : RuntimeContracts rt S0 Sw tb cell off)
    {jt : Label × List UInt8} (hjp : 0 < jt.2.length)
    (htr : TransformSpecAt (TransformEntry Host.exe rt Sr Ss cell jt) rt Sr Ss cell tb off)
    (hSs : absorbStack S0 ≤ Ss) (hfit : TransformFits Sr Ss) (hSr : Sr + 8 ≤ S)
    (hreal : KeepRealizedIn rt S Ss 4 cell) :
    CommitSpecAt (CommitEntry proveCommitLoc jt cell S) rt S cell tb off (Host.addrOf (k + 3267))
      (Host.addrOf (k + 3673)) proveCommitLoc :=
  keep_spec_placed h hC htr hSs hfit hSr hreal.realized (keep_entry hjp hSr hreal)

end

end

#guard_axioms keep_spec_closed

end ProverAsm.Commit.X64.Keep
