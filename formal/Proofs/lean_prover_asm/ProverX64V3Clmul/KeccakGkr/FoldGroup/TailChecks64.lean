module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup64

/-!
# `fold_group::<64>`'s tail blocks: the executor's checks (x86-64)

The checks `hdOk`, `colOk`, `trOk`, `mvOk`, `f192Ok`, `epOk` of the eight blocks of the tail, by
`decide +kernel`, one theorem per block; `TailFacts` uses them. One module per instance, so that
no declaration's kernel check carries another's tables.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.KeccakGkr.FoldGroup64

public section

theorem checks64_hd : hdOk b9 .r14 = true := by
  decide +kernel

theorem checks64_c0_base : colBaseOk 0 4096 ".LFoldGroup64_9" (exec b10 (colS0 0 144 .r14)) = true := by
  decide +kernel

theorem checks64_c0_a0 : colAccOk 0 (exec b10 (colS0 0 144 .r14)) = true := by
  decide +kernel

theorem checks64_c0_a1 : colAccOk 1 (exec b10 (colS0 0 144 .r14)) = true := by
  decide +kernel

theorem checks64_c0_a2 : colAccOk 2 (exec b10 (colS0 0 144 .r14)) = true := by
  decide +kernel

theorem checks64_c0_a3 : colAccOk 3 (exec b10 (colS0 0 144 .r14)) = true := by
  decide +kernel

theorem checks64_c0_a4 : colAccOk 4 (exec b10 (colS0 0 144 .r14)) = true := by
  decide +kernel

theorem checks64_c0_a5 : colAccOk 5 (exec b10 (colS0 0 144 .r14)) = true := by
  decide +kernel

theorem checks64_c0_a6 : colAccOk 6 (exec b10 (colS0 0 144 .r14)) = true := by
  decide +kernel

theorem checks64_c0_a7 : colAccOk 7 (exec b10 (colS0 0 144 .r14)) = true := by
  decide +kernel

theorem checks64_c0 : colOk b10 0 144 .r14 4096 ".LFoldGroup64_9" = true :=
  colOk_of_parts checks64_c0_base checks64_c0_a0 checks64_c0_a1 checks64_c0_a2 checks64_c0_a3 checks64_c0_a4 checks64_c0_a5 checks64_c0_a6 checks64_c0_a7

theorem checks64_t0 : trOk b11 0 4248 .r12 .r15 .r14 ".LFoldGroup64_8" = true := by
  decide +kernel

theorem checks64_c1_base : colBaseOk 1 98304 ".LFoldGroup64_11" (exec b12 (colS0 1 144 .r14)) = true := by
  decide +kernel

theorem checks64_c1_a0 : colAccOk 0 (exec b12 (colS0 1 144 .r14)) = true := by
  decide +kernel

theorem checks64_c1_a1 : colAccOk 1 (exec b12 (colS0 1 144 .r14)) = true := by
  decide +kernel

theorem checks64_c1_a2 : colAccOk 2 (exec b12 (colS0 1 144 .r14)) = true := by
  decide +kernel

theorem checks64_c1_a3 : colAccOk 3 (exec b12 (colS0 1 144 .r14)) = true := by
  decide +kernel

theorem checks64_c1_a4 : colAccOk 4 (exec b12 (colS0 1 144 .r14)) = true := by
  decide +kernel

theorem checks64_c1_a5 : colAccOk 5 (exec b12 (colS0 1 144 .r14)) = true := by
  decide +kernel

theorem checks64_c1_a6 : colAccOk 6 (exec b12 (colS0 1 144 .r14)) = true := by
  decide +kernel

theorem checks64_c1_a7 : colAccOk 7 (exec b12 (colS0 1 144 .r14)) = true := by
  decide +kernel

theorem checks64_c1 : colOk b12 1 144 .r14 98304 ".LFoldGroup64_11" = true :=
  colOk_of_parts checks64_c1_base checks64_c1_a0 checks64_c1_a1 checks64_c1_a2 checks64_c1_a3 checks64_c1_a4 checks64_c1_a5 checks64_c1_a6 checks64_c1_a7

theorem checks64_t1 : trOk b13 1 4248 .r12 .r15 .r14 ".LFoldGroup64_8" = true := by
  decide +kernel

theorem checks64_mv : mvOk b14 = true := by
  decide +kernel

theorem checks64_fl : f192Ok b15 4760 .rbx ".LFoldGroup64_14" = true := by
  decide +kernel

theorem checks64_ep : epOk b16 64 = true := by
  decide +kernel

theorem checks64 : hdOk b9 .r14 = true ∧ colOk b10 0 144 .r14 4096 ".LFoldGroup64_9" = true ∧
    trOk b11 0 4248 .r12 .r15 .r14 ".LFoldGroup64_8" = true ∧
    colOk b12 1 144 .r14 98304 ".LFoldGroup64_11" = true ∧
    trOk b13 1 4248 .r12 .r15 .r14 ".LFoldGroup64_8" = true ∧ mvOk b14 = true ∧
    f192Ok b15 4760 .rbx ".LFoldGroup64_14" = true ∧ epOk b16 64 = true :=
  ⟨checks64_hd, checks64_c0, checks64_t0, checks64_c1, checks64_t1, checks64_mv, checks64_fl, checks64_ep⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
