module

public import ProverAsm.Bus.X64.Sort.QsU.Small.Cuts
public import ProverAsm.Bus.X64.Sort.QsU.Facts

/-!
# `small_sort_network`'s facts at its cuts

`PT653`: before the merge, from `18` elements, the slice holds `pre`, then a sorted permutation of `cur`'s first half
`h = n / 2` and one of its second half.
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.Sort.QsU (Le)

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData)

/-- Before the merge: the slice `pre ++ A ++ B`, `A` and `B` sorted permutations of `cur`'s halves; `v` (ghost 20),
`n` (21), `h` (40), `v + 8 h` (41). -/
def PT653 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σc pre cur A B, RtNow 8 rt S σ xs m0 σc d ∧
    ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (pre ++ A ++ B) ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧
    A.Perm (cur.take (cur.length / 2)) ∧ A.Pairwise Le ∧ B.Perm (cur.drop (cur.length / 2)) ∧ B.Pairwise Le ∧
    18 ≤ cur.length ∧ cur.length ≤ 32 ∧ g 20 = off (reg m0 .rdi) (8 * pre.length) ∧
    g 21 = BitVec.ofNat 64 cur.length ∧ g 40 = BitVec.ofNat 64 (cur.length / 2) ∧
    g 41 = off (reg m0 .rdi) (8 * (pre.length + cur.length / 2))

end

end

end ProverAsm.Bus.X64.Sort.QsU.Small
