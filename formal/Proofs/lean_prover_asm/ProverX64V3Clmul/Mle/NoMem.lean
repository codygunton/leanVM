module

public import ProverX64V3Clmul.BlockAcc
public import ProverX64V3Clmul.Mle.MleEval.Site
public import ProverAsm.FieldLanes64.Sites.E_314883
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import all ProverX64V3Clmul.BlockAcc

/-! # The products and the reduction of `mle_eval` and `fold_ladder` access no memory (x86-64) -/

namespace ProverX64V3Clmul.Mle

open NativeRustcX64

/-- An instruction on registers alone: its effects are its successor's. -/
local macro "no_mem" : tactic => `(tactic| (intro _ _ _ _ _ _ _ _ _ _ hk h; first | exact hk _ h | exact fun v ↦ hk _ (h v)))

public section

theorem k_noMem [Kraken.Labels] : ∀ d ∈ MleEval.kProg, NoMem d := by
  simp only [MleEval.kProg, List.forall_mem_cons]
  repeat' first | exact List.forall_mem_nil _ | refine ⟨?_, ?_⟩ | no_mem

theorem rowTail_noMem [Kraken.Labels] : ∀ d ∈ MleEval.rowTailProg, NoMem d := by
  simp only [MleEval.rowTailProg, List.forall_mem_cons]
  repeat' first | exact List.forall_mem_nil _ | refine ⟨?_, ?_⟩ | no_mem

theorem e314883_noMem [Kraken.Labels] : ∀ d ∈ ProverAsm.FieldLanes64.Sites.E_314883.e314883Prog, NoMem d := by
  simp only [ProverAsm.FieldLanes64.Sites.E_314883.e314883Prog, List.forall_mem_cons]
  repeat' first | exact List.forall_mem_nil _ | refine ⟨?_, ?_⟩ | no_mem

end

end ProverX64V3Clmul.Mle
