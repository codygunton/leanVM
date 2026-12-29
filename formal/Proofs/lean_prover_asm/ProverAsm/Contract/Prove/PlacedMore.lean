module

public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverX64V3Clmul.Code.Verifier.MapBTreeMap
public import Bridge.ProverX64V3Clmul.Code.Verifier.PairDriftsortMain
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure0
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure02
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure03
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure04

/-!
# Six functions of the pinned prover that the inventory does not list

`proverFunctions` has 718 functions and stays as it is. `layout_of` runs six more: the drop of the
`BTreeMap<usize, u64>` that it builds, and the stable sort of the map's pairs with the functions that the sort reaches.
`proverFunctionsMore` lists them, each as its entry label and its ingested code.

- Callers, by direct `callq`: `layout_of` calls the drop (twice) and `driftsort_main`; `driftsort_main` calls
  `drift::sort`; `drift::sort` calls `quicksort`; `quicksort` calls `drift::sort`, `median3_rec` and `sort8_stable`.
- Why the inventory lacks them: the ingestion takes the callees of `layout_of` only while their names hold a path of
  the prover or of `verifier`. These are functions of `core` and `alloc`, compiled for the crate `verifier`. The list of
  callees that are left out names the two that `layout_of` calls.

`MorePlaced`: the six are in the program. `PlacedMoreParsed.lean` compares the six with a second reader of the assembly.
-/

namespace ProverAsm.Contract.Prove.PlacedMore

open NativeRustcX64 ProverAsm.Statement.X64

set_option Elab.async false

@[expose] public section

/-- **The six functions**: the drop of a `BTreeMap<usize, u64>`, `driftsort_main`, `median3_rec`, `sort8_stable`,
`drift::sort` and `quicksort`. -/
def proverFunctionsMore : List (String × Program) := [
    (ProverX64V3Clmul.Verifier.MapBTreeMap.entryLabel, ProverX64V3Clmul.Verifier.MapBTreeMap.code),
    (ProverX64V3Clmul.Verifier.PairDriftsortMain.entryLabel, ProverX64V3Clmul.Verifier.PairDriftsortMain.code),
    (ProverX64V3Clmul.Verifier.SortByClosure0.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure0.code),
    (ProverX64V3Clmul.Verifier.SortByClosure02.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure02.code),
    (ProverX64V3Clmul.Verifier.SortByClosure03.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure03.code),
    (ProverX64V3Clmul.Verifier.SortByClosure04.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure04.code)]

/-- **The six functions are in the program.** -/
def MorePlaced [Host] : Prop := ∀ f ∈ proverFunctionsMore, ∃ k, Placed f.2 k

end

public section

/-- The function at place `b` of the list. -/
theorem MorePlaced.at [Host] (h : MorePlaced) (b : Nat) {l : String} {F : Program}
    (hb : proverFunctionsMore[b]? = some (l, F)) : ∃ k, Placed F k := h (l, F) (List.mem_of_getElem? hb)

end

end ProverAsm.Contract.Prove.PlacedMore
