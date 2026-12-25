module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup8

/-!
# `fold_group::<8>`'s tail blocks: the executor's checks (x86-64)

The checks `hdOk`, `colOk`, `trOk`, `mvOk`, `f192Ok`, `epOk` of the eight blocks of the tail, by
`decide +kernel`, one theorem per block; `TailFacts` uses them. One module per instance, so that
no declaration's kernel check carries another's tables.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.KeccakGkr.FoldGroup8

public section

theorem checks8_hd : hdOk b6 .r14 = true := by
  decide +kernel

theorem checks8_c0 : colOk b7 0 152 .r14 512 ".LFoldGroup8_6" = true := by
  decide +kernel

theorem checks8_t0 : trOk b8 0 664 .r12 .r15 .r14 ".LFoldGroup8_5" = true := by
  decide +kernel

theorem checks8_c1 : colOk b9 1 152 .r14 12288 ".LFoldGroup8_8" = true := by
  decide +kernel

theorem checks8_t1 : trOk b10 1 664 .r12 .r15 .r14 ".LFoldGroup8_5" = true := by
  decide +kernel

theorem checks8_mv : mvOk b11 = true := by
  decide +kernel

theorem checks8_fl : f192Ok b12 1176 .rbx ".LFoldGroup8_11" = true := by
  decide +kernel

theorem checks8_ep : epOk b13 8 = true := by
  decide +kernel

theorem checks8 : hdOk b6 .r14 = true ∧ colOk b7 0 152 .r14 512 ".LFoldGroup8_6" = true ∧
    trOk b8 0 664 .r12 .r15 .r14 ".LFoldGroup8_5" = true ∧
    colOk b9 1 152 .r14 12288 ".LFoldGroup8_8" = true ∧
    trOk b10 1 664 .r12 .r15 .r14 ".LFoldGroup8_5" = true ∧ mvOk b11 = true ∧
    f192Ok b12 1176 .rbx ".LFoldGroup8_11" = true ∧ epOk b13 8 = true :=
  ⟨checks8_hd, checks8_c0, checks8_t0, checks8_c1, checks8_t1, checks8_mv, checks8_fl, checks8_ep⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
