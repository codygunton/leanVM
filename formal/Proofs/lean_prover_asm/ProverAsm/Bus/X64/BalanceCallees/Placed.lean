module

public import ProverAsm.Bus.X64.BalanceCallees.GrowOne
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Spec
public import ProverAsm.Bus.X64.Sort.IpnUU.Spec
public import ProverAsm.Bus.X64.Sort.InsUU.Spec
public import ProverAsm.Bus.X64.Sort.InsBlocks.Spec
public import ProverAsm.Heavy

/-!
# The growths and sorts that `prove_balance` calls, for the placed code

Each contract follows from the placed code of the callee and of what it calls, and from the contracts of `malloc` and
`realloc` with `Sr` bytes of stack:

- `term_grow_one_placed`, `leaf_block_grow_one_placed`: `grow_one` of the terms and of the blocks;
- `reserve_pairs_placed`, `reserve_words_placed`: `do_reserve_and_handle` for elements of `16` and of `8` bytes;
- `insertion_uu_placed`, `ipnsort_uu_placed`: the two sorts of the shapes, which call no function of the C library;
- `insertion_blocks_placed`: the sort of a group of at most `20` blocks.

The sort of a larger group, `driftsort_main<&LeafBlock>` (`DriftsortBlocksSpec`), is not here.
-/

namespace ProverAsm.Bus.X64.BalanceCallees

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Statement.RawVec ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Contract.Sort
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Std ProverX64V3Clmul.Runtime

public section

/-- The stack of `ipnsort<(usize, usize)>`: its callee `quicksort` recurses to a depth of at most `127`. -/
@[expose] def ipnsortUUStack : Nat := 1408 + 56 + (40 + 848) + 848 * (127 + 1)

variable [Host] {rt : Runtime} {S Sr k kf : Nat}

/-- **`RawVec<(Source, F192)>::grow_one`**, from the allocator's contracts. -/
theorem term_grow_one_placed (hp : Placed LeafSourceGrowOne.code k) (hf : Placed FinishGrowCore.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : TermGrowOneSpec rt S :=
  GrowOne.term_grow_one_spec hp (fg_spec hf hmal hre (S := Sr + 80) (Nat.le_refl _)) (by omega)

/-- **`RawVec<LeafBlock>::grow_one`**, from the allocator's contracts. -/
theorem leaf_block_grow_one_placed (hp : Placed LeafLeafBlockGrowOne.code k) (hf : Placed FinishGrowCore.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : LeafBlockGrowOneSpec rt S :=
  GrowOne.leaf_block_grow_one_spec hp (fg_spec hf hmal hre (S := Sr + 80) (Nat.le_refl _)) (by omega)

/-- **`do_reserve_and_handle` for `16` bytes an element**, from the allocator's contracts. -/
theorem reserve_pairs_placed (hp : Placed ReserveCore.code k) (hf : Placed FinishGrowCore.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) :
    ReserveSpecFor coreReserveSym 16 8 true rt S :=
  X64.Reserve.reserve_core_spec hp hf hmal hre hS (by decide) (Nat.dvd_refl 8) (by decide)

/-- **`do_reserve_and_handle` for `8` bytes an element**, from the allocator's contracts. -/
theorem reserve_words_placed (hp : Placed ReserveCore.code k) (hf : Placed FinishGrowCore.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) :
    ReserveSpecFor coreReserveSym 8 8 true rt S :=
  X64.Reserve.reserve_core_spec hp hf hmal hre hS (by decide) (Nat.dvd_refl 8) (by decide)

/-- **`insertion_sort_shift_left<(usize, usize)>`**, for the placed code. -/
theorem insertion_uu_placed (hp : Placed UsizeUsizeLt.code k) : InsertionUUSpec rt S :=
  Sort.InsUU.insertion_uu_spec hp

/-- **`ipnsort<(usize, usize)>`**, for the placed code of the sort and its callees. -/
theorem ipnsort_uu_placed {kq kH kM k8 : Nat} (hp : Placed UsizeUsizeLt4.code k)
    (hq : Placed UsizeUsizeLt6.code kq) (hH : Placed UsizeUsizeLt5.code kH) (hM : Placed UsizeUsizeLt2.code kM)
    (h8 : Placed UsizeUsizeLt3.code k8) (hS : ipnsortUUStack ≤ S) : IpnsortUUSpec rt S :=
  Sort.IpnUU.ipnsort_spec hp (Sort.QsK.SsUU.quicksort_spec hq hH hM h8 127 S hS)
    (Nat.le_trans (by decide) hS)

/-- **`insertion_sort_shift_left<&LeafBlock>`**, for the placed code. -/
theorem insertion_blocks_placed (hp : Placed LeafLeafBlockClosure03.code k) : InsertionBlocksSpec rt S :=
  Sort.InsBlocks.insertion_blocks_spec hp

end

#guard_axioms term_grow_one_placed
#guard_axioms leaf_block_grow_one_placed
#guard_axioms reserve_pairs_placed
#guard_axioms reserve_words_placed
#guard_axioms insertion_uu_placed
#guard_axioms ipnsort_uu_placed
#guard_axioms insertion_blocks_placed

end ProverAsm.Bus.X64.BalanceCallees
