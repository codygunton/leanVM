module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup16

/-!
# `fold_group::<16>`'s tail blocks: the executor's checks (x86-64)

The checks `hdOk`, `colOk`, `trOk`, `mvOk`, `f192Ok`, `epOk` of the eight blocks of the tail, by
`decide +kernel`, one theorem per block; `TailFacts` uses them. One module per instance, so that
no declaration's kernel check carries another's tables.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.KeccakGkr.FoldGroup16

public section

theorem checks16_hd : hdOk b9 .rbx = true := by
  decide +kernel

theorem checks16_c0 : colOk b10 0 1704 .rbx 1024 ".LFoldGroup16_8" = true := by
  decide +kernel

theorem checks16_t0 : trOk b11 0 168 .r15 .rdx .rbx ".LFoldGroup16_7" = true := by
  decide +kernel

theorem checks16_c1 : colOk b12 1 1704 .rbx 24576 ".LFoldGroup16_10" = true := by
  decide +kernel

theorem checks16_t1 : trOk b13 1 168 .r15 .rdx .rbx ".LFoldGroup16_7" = true := by
  decide +kernel

theorem checks16_mv : mvOk b14 = true := by
  decide +kernel

theorem checks16_fl : f192Ok b15 680 .r14 ".LFoldGroup16_13" = true := by
  decide +kernel

theorem checks16_ep : epOk b16 16 = true := by
  decide +kernel

theorem checks16 : hdOk b9 .rbx = true ∧ colOk b10 0 1704 .rbx 1024 ".LFoldGroup16_8" = true ∧
    trOk b11 0 168 .r15 .rdx .rbx ".LFoldGroup16_7" = true ∧
    colOk b12 1 1704 .rbx 24576 ".LFoldGroup16_10" = true ∧
    trOk b13 1 168 .r15 .rdx .rbx ".LFoldGroup16_7" = true ∧ mvOk b14 = true ∧
    f192Ok b15 680 .r14 ".LFoldGroup16_13" = true ∧ epOk b16 16 = true :=
  ⟨checks16_hd, checks16_c0, checks16_t0, checks16_c1, checks16_t1, checks16_mv, checks16_fl, checks16_ep⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
