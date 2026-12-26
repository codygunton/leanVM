module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup32

/-!
# `fold_group::<32>`'s tail blocks: the executor's checks (x86-64)

The checks `hdOk`, `colOk`, `trOk`, `mvOk`, `f192Ok`, `epOk` of the eight blocks of the tail, by
`decide +kernel`, one theorem per block; `TailFacts` uses them. One module per instance, so that
no declaration's kernel check carries another's tables.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.KeccakGkr.FoldGroup32

public section

theorem checks32_hd : hdOk b9 .r14 = true := by
  decide +kernel

theorem checks32_c0_base : colBaseOk 0 2048 ".LFoldGroup32_8" (exec b10 (colS0 0 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c0_a0 : colAccOk 0 (exec b10 (colS0 0 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c0_a1 : colAccOk 1 (exec b10 (colS0 0 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c0_a2 : colAccOk 2 (exec b10 (colS0 0 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c0_a3 : colAccOk 3 (exec b10 (colS0 0 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c0_a4 : colAccOk 4 (exec b10 (colS0 0 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c0_a5 : colAccOk 5 (exec b10 (colS0 0 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c0_a6 : colAccOk 6 (exec b10 (colS0 0 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c0_a7 : colAccOk 7 (exec b10 (colS0 0 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c0 : colOk b10 0 1704 .r14 2048 ".LFoldGroup32_8" = true :=
  colOk_of_parts checks32_c0_base checks32_c0_a0 checks32_c0_a1 checks32_c0_a2 checks32_c0_a3 checks32_c0_a4 checks32_c0_a5 checks32_c0_a6 checks32_c0_a7

theorem checks32_t0 : trOk b11 0 168 .r15 .rdx .r14 ".LFoldGroup32_7" = true := by
  decide +kernel

theorem checks32_c1_base : colBaseOk 1 49152 ".LFoldGroup32_10" (exec b12 (colS0 1 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c1_a0 : colAccOk 0 (exec b12 (colS0 1 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c1_a1 : colAccOk 1 (exec b12 (colS0 1 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c1_a2 : colAccOk 2 (exec b12 (colS0 1 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c1_a3 : colAccOk 3 (exec b12 (colS0 1 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c1_a4 : colAccOk 4 (exec b12 (colS0 1 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c1_a5 : colAccOk 5 (exec b12 (colS0 1 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c1_a6 : colAccOk 6 (exec b12 (colS0 1 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c1_a7 : colAccOk 7 (exec b12 (colS0 1 1704 .r14)) = true := by
  decide +kernel

theorem checks32_c1 : colOk b12 1 1704 .r14 49152 ".LFoldGroup32_10" = true :=
  colOk_of_parts checks32_c1_base checks32_c1_a0 checks32_c1_a1 checks32_c1_a2 checks32_c1_a3 checks32_c1_a4 checks32_c1_a5 checks32_c1_a6 checks32_c1_a7

theorem checks32_t1 : trOk b13 1 168 .r15 .rdx .r14 ".LFoldGroup32_7" = true := by
  decide +kernel

theorem checks32_mv : mvOk b14 = true := by
  decide +kernel

theorem checks32_fl : f192Ok b15 680 .rbx ".LFoldGroup32_13" = true := by
  decide +kernel

theorem checks32_ep : epOk b16 32 = true := by
  decide +kernel

theorem checks32 : hdOk b9 .r14 = true ∧ colOk b10 0 1704 .r14 2048 ".LFoldGroup32_8" = true ∧
    trOk b11 0 168 .r15 .rdx .r14 ".LFoldGroup32_7" = true ∧
    colOk b12 1 1704 .r14 49152 ".LFoldGroup32_10" = true ∧
    trOk b13 1 168 .r15 .rdx .r14 ".LFoldGroup32_7" = true ∧ mvOk b14 = true ∧
    f192Ok b15 680 .rbx ".LFoldGroup32_13" = true ∧ epOk b16 32 = true :=
  ⟨checks32_hd, checks32_c0, checks32_t0, checks32_c1, checks32_t1, checks32_mv, checks32_fl, checks32_ep⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
