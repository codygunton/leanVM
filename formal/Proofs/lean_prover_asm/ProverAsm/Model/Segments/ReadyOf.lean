module

public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.ReadyDef

/-!
# The tests before a dispatch give what the merge's claim takes

`ready_of_prep`: `DispatchReady` from `prep`. `dispatchSoundRel_of_step`: the merge's claim (`DispatchSoundRel`) from the step of the merge's invariant.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan GPowTable LawfulGPowTable StRelG MemRel Arms)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T]

omit [SharedGPowTable T] in
/-- **The tests before a dispatch give what the merge's claim takes from them.** -/
theorem ready_of_prep {plan : Plan} {threads : Nat} {s v : WalkState T} {p : Prediction Arg} {n : Nat} (h : prep (execDriver plan) threads s (.ready p n v)) :
    DispatchReady plan threads p n v := by
  obtain ⟨u, heap0, hsu, -, hat2, hq, h1, h2, h3⟩ := prep_ready h
  refine ⟨⟨_, heap0, ?_, hq⟩, h1, h2, h3, prep_args h, prep_args_nodup h, prep_cursors h, prep_pc h⟩
  rw [hat2]
  exact Reaches.nextFree_le (Execute.arms T) hsu

end

end ProverAsm.Model.Segments
