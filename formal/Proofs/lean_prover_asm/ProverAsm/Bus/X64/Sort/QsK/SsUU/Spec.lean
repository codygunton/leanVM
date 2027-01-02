module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Step
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Top
public import ProverAsm.Bus.X64.Sort.QsK.Quick
public import ProverAsm.Bus.X64.Sort.QsK.UU
public import ProverAsm.Bus.X64.Sort.HeapK.UU
public import ProverAsm.Bus.X64.Sort.Median3K.UU
public import ProverAsm.Bus.X64.Sort.Sort8K.UU
public import ProverAsm.Heavy

/-!
# `quicksort<(usize, usize)>`'s contract

`ss_done`: from `ss`, the small sort returns (`ss_step` into the frame's top, then `top_done`). `quicksort_nostop`: placed
at `k`, with `heapsort`, `median3_rec` and `sort8_stable` placed, it meets `QuicksortSpec` for limits at most `L` with
`1408 + 56 + 40 + 848 + 848 (L + 1)` bytes of stack (`spec_of_ss`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {k : Nat}

/-- **The small sort's step**: from `ss`, with `40 + 848` bytes of stack, the small sort returns. -/
theorem ss_done (hs8 : Sort8S NoStop sort8UULabel rt 40 PairAt 16 LexLe)
    (hp : Placed ProverX64V3Clmul.Std.UsizeUsizeLt6.code k) : SsStep UU.C rt k (40 + uu.F) :=
  fun _ _ _ _ _ _ _ hS hpre hA => (ss_step hs8 hp hpre hS hA).bind fun _ h =>
    h.elim (.done _) fun ⟨_, _, hA'⟩ => top_done hp hpre (by omega) hA'

/-- **`quicksort<(usize, usize)>` meets its contract without a stop** for limits at most `L`, with
`1408 + 56 + 40 + 848 + 848 (L + 1)` bytes of stack, given `heapsort`, `median3_rec` and `sort8_stable` placed. -/
theorem quicksort_nostop {kH kM k8 : Nat} (hp : Placed ProverX64V3Clmul.Std.UsizeUsizeLt6.code k)
    (hH : Placed ProverX64V3Clmul.Std.UsizeUsizeLt5.code kH) (hM : Placed ProverX64V3Clmul.Std.UsizeUsizeLt2.code kM)
    (h8 : Placed ProverX64V3Clmul.Std.UsizeUsizeLt3.code k8) (L S : Nat)
    (hS : 1408 + 56 + (40 + uu.F) + uu.F * (L + 1) ≤ S) : QuicksortS NoStop quicksortUULabel rt S PairAt 16 LexLe L :=
  spec_of_ss UU.C frameOk_uu hp (hp.label (j := 0) rfl) (fun _ hS => Median3K.UU.median3_nostop hM hS) (by decide)
    (fun _ _ hS => HeapK.UU.heapsort_nostop hH hS) (ss_done (Sort8K.UU.sort8_nostop h8 le_rfl) hp) L S hS

end

#guard_axioms quicksort_nostop

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
