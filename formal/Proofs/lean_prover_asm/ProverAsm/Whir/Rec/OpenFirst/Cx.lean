module

public import ProverAsm.Whir.Rec.OpenFirst.ReadAt

/-!
# The openings of level 0: what stays true of the state at directive 3244

`OpenCx`: what the code from directive 3524 on reads of the state `mQ` at directive 3244. Each stretch takes it beside its own cut, which says by `Since` that the cut's state has the same words and blocks.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir
open LeanVM.Parameters

@[expose] public section

/-- **What the opening reads of `mQ`.** `fixed`: the kept words of the frame. `queries`: the queries' buffer `qp`, of `qc` bytes, is held, and it has the queries `qs`; there is one, they are at most 1000, and each is
a leaf of the tree. `opened`: the blocks of the stack's commitment are held. -/
structure OpenCx [Kraken.Labels] (a : RecArgs) (m0 mQ : MachineData) (own : List (BitVec 64 × Nat)) (qp : BitVec 64) (qc : Nat) (qs : List Nat) : Prop where
  fixed : RecFixed a m0 mQ
  queries : (qp, qc) ∈ own ∧ 8 * qs.length ≤ qc ∧ UsizesAt mQ.dmem qp qs ∧ qp.toNat % 8 = 0
  some : qs ≠ []
  few : qs.length ≤ 1000
  range : ∀ q ∈ qs, q < 2 ^ dom a
  opened : ∀ b ∈ a.openedBlocks m0.dmem, b ∈ own

theorem ReadAt.cx [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {m0 mQ : MachineData} {own : List (BitVec 64 × Nat)}
    {qp : BitVec 64} {qc : Nat} {qs : List Nat} {v2 : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {gp rp : BitVec 64} {gc rc : Nat} {m : MachineData}
    (h : ReadAt rt S σ T pool wp tb cell sc a m0 mQ own qp qc qs v2 σ' lines gp rp gc rc m) : OpenCx a m0 mQ own qp qc qs :=
  ⟨h.fixed, h.queries, h.some, h.few, h.range, h.opened⟩

end

end ProverAsm.Whir.Rec.OpenFirst
