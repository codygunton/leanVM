module

public import ProverAsm.Bus.X64.LayoutOf.StableSort

/-!
# The pair sort on a sorted slice: the contracts

`BTreeMap<usize, u64>::from_iter` sorts its pairs by their first word (`driftsort_main`,
`PairDriftsortSpec`'s function). In `layout_of` the pairs come sorted, so the narrow contracts here
cover only that input, and on it neither function stops (no allocation, no panic): they are `Spec`s,
which imply `SpecOrStop` and `SpecOrAlloc` (decision 14(c)). They cover `len` pairs, `3 ≤ len ≤ 256`, whose first words do not descend
(`xs.Pairwise pairLe`). Then `driftsort_main` sorts in its frame's scratch, with no allocation, and
`drift::sort` finds one run, the whole slice, and returns: the slice is left as it is, which is
`xs.mergeSort pairLe` (`List.mergeSort_of_pairwise`).

- `SortedPairDriftsortSpec`: `driftsort_main`, `PairDriftsortSpec` on these inputs, with `HoleKept`.
- `PairDriftSpec`: `drift::sort` (`DriftPre`, `DriftPost`), `driftsort_main`'s callee: on `3 ≤ len < 4097`
  such pairs it changes memory only on its stack.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.PairSort

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

/-- `core::slice::sort::stable::drift::sort` for `BTreeMap<usize, u64>::from_iter`'s pairs. -/
def driftLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable5drift4sortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBW_7sort_byNCINvXs1o_NtNtNtB18_11collections5btree3mapINtB1U_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorBW_E9from_iterINtNtNtB2R_8adapters3zip3ZipINtNtNtB18_3vec9into_iter8IntoIterjEIB4b_yEEE0E0ECs2L9M1WNSt1a_8verifier"

section
variable [Kraken.Labels]

/-- `drift::sort`'s entry on sorted pairs, with the runtime at `σ` and `S` bytes of stack: `xs` (pairs)
at RDI, their number in RSI, `3 ≤ len < 4097`; the slice off the stack, none of it the runtime's; their
first words not descending; the direction flag clear. The scratch (RDX, RCX), the eager flag (R8) and
the closure (R9) are not read on this path. -/
def DriftPre (rt : Runtime) (S : Nat) (σ : RtState) (xs : List (List Nat)) (m : MachineData) : Prop :=
  let v := reg m .rdi
  RtPre rt S σ m ∧ ElemsAt m.dmem v 2 xs ∧ (reg m .rsi).toNat = xs.length ∧
    Regions σ m S [(v, 16 * xs.length)] ∧ m.df = false ∧ xs.Pairwise (fun a b ↦ pairLe a b) ∧
    3 ≤ xs.length ∧ xs.length < 4097

/-- `drift::sort`'s return on sorted pairs: memory changes only on the stack (`RtPost`, the runtime as
it was), the hole left alone, the direction flag clear. -/
def DriftPost (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  RtPost rt S σ σ (fun _ ↦ False) m m' ∧ HoleKept m m' ∧ m'.df = false

end

/-- **`drift::sort`'s contract on sorted pairs.** -/
def PairDriftSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, Spec (Kraken.label! driftLabel) (DriftPre rt S σ xs) (DriftPost rt S σ)

/-- **The pair sort's contract on sorted pairs**: `PairDriftsortSpec` for `3 ≤ len ≤ 256` pairs whose
first words do not descend, with the hole left alone (decision 11). -/
def SortedPairDriftsortSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, Spec (Kraken.label! pairDriftsortLabel)
    (fun m ↦ StableSortPre rt S σ 2 (fun _ _ ↦ True) [] pairDriftsortGot xs m ∧
      xs.Pairwise (fun a b ↦ pairLe a b) ∧ 3 ≤ xs.length ∧ xs.length ≤ 256)
    (fun m m' ↦ StableSortPost rt S σ 2 pairLe pairLe_order xs m m' ∧ HoleKept m m')

end ProverAsm.Bus.X64.LayoutOf.PairSort

end
