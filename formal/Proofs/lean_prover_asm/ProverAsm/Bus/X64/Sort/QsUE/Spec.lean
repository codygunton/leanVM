module

public import ProverAsm.Bus.X64.Sort.QsUE.Code
public import ProverAsm.Bus.X64.Sort.QsL.Loop
public import ProverAsm.Bus.X64.Sort.HeapK.UE
public import ProverAsm.Bus.X64.Sort.SmallE.Spec
public import ProverAsm.Heavy

/-!
# `quicksort<(usize, F192)>`'s contract

`quicksort_nostop`: with its small sort, `heapsort` and `median3_rec` placed, it returns with the slice sorted for limits at most `L`, given `1664 + 96 (L + 1)` bytes of stack.
-/

namespace ProverAsm.Bus.X64.Sort.QsUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverX64V3Clmul.Whir

set_option Elab.async false

@[expose] public section

/-- **`quicksort<(usize, F192)>` returns, the slice sorted**, for limits at most `L` with `1664 + 96 (L + 1)` bytes of stack. -/
theorem quicksort_nostop [Host] {rt : Runtime} {k k3 k4 k2 : Nat}
    (hp : Placed TransposeForwardNttSparseExtClosure0Closure05.code k)
    (hss : Placed TransposeForwardNttSparseExtClosure0Closure03.code k3)
    (hH : Placed TransposeForwardNttSparseExtClosure0Closure04.code k4)
    (hM : Placed TransposeForwardNttSparseExtClosure0Closure02.code k2) (L S : Nat) (hS : 1664 + 96 * (L + 1) ≤ S) :
    QuicksortS NoStop quicksortUsizeELabel rt S UsizeEAt 32 Le L :=
  QsL.spec (E := EE) CE sE_ok hp (hp.label (j := 0) rfl) (fun _ h => SmallE.small_sort_nostop hss h)
    (fun _ _ h => HeapK.UE.heapsort_nostop hH (by omega)) (fun _ h => Median3K.UE.median3_nostop hM (by omega)) L S hS

end

#guard_axioms quicksort_nostop

end ProverAsm.Bus.X64.Sort.QsUE
