module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Top
public import ProverAsm.Bus.X64.Sort.HeapK.Range
public import ProverAsm.Bus.X64.Sort.Median3K.Range
public import ProverAsm.Bus.X64.Sort.Sort8K.Range
public import ProverAsm.Heavy

/-!
# `quicksort<Range<usize>>` meets its contract

`quicksort_nostop`: with its callees placed, `median3_rec`'s, `heapsort`'s and `sort8_stable`'s contracts and the small
sort's step (`ss_done`), the monomorph meets `QuicksortSpec` for limits at most `L` with
`1408 + 24 + (40 + 864) + 864 (L + 1)` bytes of stack (`QsK.spec_of_ss`), ranges ordered by their start.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort

set_option Elab.async false

@[expose] public section

/-- **`quicksort<Range<usize>>` meets its contract without a stop** for limits at most `L`, its callees placed. -/
theorem quicksort_nostop [Host] {rt : Runtime} {k km kh k8 : Nat}
    (hp : Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure05.code k)
    (hpm : Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure02.code km)
    (hph : Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure04.code kh)
    (hp8 : Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure03.code k8) :
    ∀ L S, 1408 + 24 + (40 + rng.F) + rng.F * (L + 1) ≤ S →
      QuicksortS NoStop quicksortRangeLabel rt S PairAt 16 (fun x y => x.1 ≤ y.1) L :=
  spec_of_ss QsK.Range.C frameOk_rng hp (hp.label (j := 0) rfl)
    (fun _ hS => Median3K.Range.median3_nostop hpm hS) (by decide : 1 ≤ 33)
    (fun _ _ hS => HeapK.Range.heapsort_nostop hph hS) (ss_done (Sort8K.Range.sort8_nostop hp8 le_rfl) hp)

end

#guard_axioms quicksort_nostop

end ProverAsm.Bus.X64.Sort.QsK.SsRng
