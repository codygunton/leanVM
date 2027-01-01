module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_06

/-!
# C1.05:returns and C1.06:returns

`Deployment.C1.Target.mleEval_alloc_libc` and `mleEvalPar_alloc_libc`: the same calls as `C1.05` and `C1.06`, with the premises of their `MleEvalPre` and `MleEvalParPre`, and the condition `FewThreads T ∧ …` under which a stop is a
failed allocation. Each row is the row of its call (`rowC1_05`, `rowC1_06`) with its premises and the condition, two premises each.

- `FewThreads T`: `T < 2 ^ 56`, `T` the pool's thread count (`Stop.threadCount`).
- `table.length = 2 ^ point.length` (`mle_eval`), `ParFits table.length point.length` (`mle_eval_par`): the sizes read at the entry.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC1_05_returns : Row :=
  let e := rowC1_05.stops.getD 1 default |>.id
  { rowC1_05 with
    id := "C1.05:returns", thm := "Deployment.C1.Target.mleEval_alloc_libc", work := ["C1.05:returns"]
    premises := (rowC1_05.premises.map fun p ↦ { p with name := p.name.replace "pre.MleEvalPre." "MleEvalPre." }) ++ [
      atHost e "FewThreads" (fun h s ↦ letI : Host := h; decide (s.threadCount < 2 ^ 56)) (fun h s ↦ letI : Host := h; s!"T {s.threadCount}"),
      atStop e "length" (fun s ↦ decide ((s.reg .rdx).toNat = 2 ^ (s.reg .r8).toNat)) fun s ↦ s!"rdx {s.reg .rdx}, r8 {s.reg .r8}"] }

def rowC1_06_returns : Row :=
  let e := rowC1_06.stops.getD 0 default |>.id
  { rowC1_06 with
    id := "C1.06:returns", thm := "Deployment.C1.Target.mleEvalPar_alloc_libc", work := ["C1.06:returns"]
    premises := (rowC1_06.premises.map fun p ↦ { p with name := p.name.replace "pre.MleEvalParPre." "MleEvalParPre." }) ++ [
      atHost e "FewThreads" (fun h s ↦ letI : Host := h; decide (s.threadCount < 2 ^ 56)) (fun h s ↦ letI : Host := h; s!"T {s.threadCount}"),
      atStop e "ParFits" (fun s ↦ decide ((s.reg .rdx).toNat ≤ 2 ^ (s.reg .r8).toNat ∧ 3 ≤ (s.reg .r8).toNat ∧ (s.reg .rdx).toNat % 2 ^ min (s.reg .r8).toNat 10 = 0)) fun s ↦ s!"rdx {s.reg .rdx}, r8 {s.reg .r8}"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
