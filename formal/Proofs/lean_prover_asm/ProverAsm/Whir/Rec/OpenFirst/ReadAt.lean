module

public import ProverAsm.Whir.Rec.OpenFirst.State

/-!
# The openings of level 0: what the code after `rows` starts from

`ReadAt`: the state at directive 3293 with what the code from there on reads of the state `mQ` at directive 3244. Each stretch after this cut takes it, with the entry's `RecEntry` and `RecImage`.
`Runtime/Witness/Joint/States/RecRead.lean` has a state with two threads where all of these hold together.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir
open LeanVM.Parameters

@[expose] public section

/-- **Directive 3293, for the code after it.** `read` is the cut. `fixed`: the kept words of the frame. `queries`: the queries' buffer `qp`, of `qc` bytes, is held, and it has the queries `qs`; there is one, they are
at most 1000, and each is a leaf of the tree. `opened`: the blocks of the stack's commitment are held. -/
structure ReadAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mQ : MachineData) (own : List (BitVec 64 × Nat))
    (qp : BitVec 64) (qc : Nat) (qs : List Nat) (v2 : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (gp rp : BitVec 64) (gc rc : Nat) (m : MachineData) : Prop where
  read : RowsRead rt S σ T pool wp tb cell sc a m0 mQ own qp qs v2 σ' lines gp rp gc rc m
  fixed : RecFixed a m0 mQ
  queries : (qp, qc) ∈ own ∧ 8 * qs.length ≤ qc ∧ UsizesAt mQ.dmem qp qs ∧ qp.toNat % 8 = 0
  some : qs ≠ []
  few : qs.length ≤ 1000
  range : ∀ q ∈ qs, q < 2 ^ dom a
  opened : ∀ b ∈ a.openedBlocks m0.dmem, b ∈ own

end

end ProverAsm.Whir.Rec.OpenFirst
