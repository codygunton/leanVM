module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Task.Spec

/-!
# `mle_eval`'s contract on the dispatching thread, from the one on any thread (x86-64)

`mleEval_spec_of_task`: `MleEvalSpec` from `MleEvalTaskSpec`. The dispatcher's precondition gives the one
on any thread (`MleEvalPre.task`), and a run that writes the stack and the result and gives nothing
leaves the pool ready (`post_plain`). On a table of another length `mle_eval` panics (`head`).
-/

namespace ProverX64V3Clmul.Mle.MleEval.Task

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalSpec MleEvalTaskSpec)

public section

/-- **`mle_eval`'s contract on the dispatching thread** (`MleEvalSpec`), from the one on any thread. -/
theorem mleEval_spec_of_task [Host] {k : Nat} (hp : Placed Field.MultilinearMleEval.code k) {rt : Runtime}
    {S : Nat} {cell tb : BitVec 64} {off : Nat} (hS : 160 ≤ S) (h : MleEvalTaskSpec rt S) :
    MleEvalSpec rt S cell tb off := by
  intro σ T pool wp sc table point _ _ m0 hpre
  by_cases hlen : table.length = 2 ^ point.length
  · refine (h σ table point m0 (hpre.task hlen)).mono fun st hst ↦ ?_
    rcases hst with ⟨hpc, hrsp, σ', hrt, hng, hlive, hdf, hhk, hval⟩ | hst
    · exact .inl ⟨hpc, hrsp, post_plain hpre (PackedEq.Frame.of_noGift hrt hng) hlive hrt.1 hdf hhk hval⟩
    · exact .inr (Shim.atStop_of_atAllocFailure hst)
  · obtain ⟨-, hal, hrt, -, -, hdx, -, hr8, hle, -⟩ := hpre
    have hne : (reg m0 .rdx).toNat ≠ 2 ^ (reg m0 .r8).toNat := by rw [hdx, hr8]; exact hlen
    exact head hp (geo hrt.1 hS).st hal (by rw [hr8]; exact hle) (fun _ h ↦ .inr h)
      (fun _ H _ ↦ absurd H.len hne) (fun _ H _ _ ↦ absurd H.len hne) fun _ H _ ↦ absurd H.len hne

end

#guard_axioms ProverX64V3Clmul.Mle.MleEval.Task.mleEval_spec_of_task

end ProverX64V3Clmul.Mle.MleEval.Task
