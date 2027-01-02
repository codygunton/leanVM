module

public import ProverAsm.Bus.X64.Sort.InsUU.Spec
public import ProverAsm.Bus.X64.Sort.InsBlocks.Spec
public import ProverAsm.Contract.Sort.Hole

/-!
# The insertion sorts leave the hole alone

`insertion_uu_hole` and `insertion_blocks_hole`: `insertion_sort_shift_left` on pairs of `usize`s and on pointers to
`LeafBlock`s returns with the slice sorted, with any stack, and maps no byte of the runtime's hole.
-/

namespace ProverAsm.Bus.X64.Sort.InsUU

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

@[expose] public section

/-- **`insertion_sort_shift_left<(usize, usize)>` returns, the slice sorted and the hole left alone.** -/
theorem insertion_uu_hole [Host] {k S : Nat} (hp : Placed ProverX64V3Clmul.Std.UsizeUsizeLt4.code k) (rt : Runtime) :
    SortHoleSpec insertionUULabel rt S PairAt 16 2 (List.Pairwise LexLe) :=
  sort_hole pairAt_mapped rt fun _ _ => insertion_uu_nostop hp

/-- **`insertion_sort_shift_left<&LeafBlock>` returns, the pointers sorted and the hole left alone.** -/
theorem insertion_blocks_hole [Host] {k S n1 : Nat} (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure03.code k)
    (rt : Runtime) : BlocksHoleSpec insertionBlocksLabel rt S 2 n1 :=
  blocks_hole rt fun _ _ σ ps key _ => InsBlocks.insertion_blocks_nostop hp σ ps key

end

#guard_axioms insertion_uu_hole
#guard_axioms insertion_blocks_hole

end ProverAsm.Bus.X64.Sort.InsUU
