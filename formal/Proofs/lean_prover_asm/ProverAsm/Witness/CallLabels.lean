module

public import ProverAsm.Witness.ImageProveFits
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom

/-!
# The data labels of a host for a whole call

The labels of Prove's image, then those of the executor's own objects (`execOnly`). So a label of Prove's image has the
same window as in `proveLabels`.
-/

namespace ProverAsm.Witness.CallLabels

open ProverAsm.Witness.ImageWindows

@[expose] public section

/-- The labels with a window. -/
def callLabels : List Label := proveLabels ++ labels ProverX64V3Clmul.Execute.ExecOnce.execOnly

theorem prove_few : proveLabels.length ≤ 4096 := by decide +kernel

theorem prove_mem {l : Label} (h : l ∈ proveLabels) : l ∈ callLabels := List.mem_append_left _ h

theorem idx_prove {l : Label} (h : l ∈ proveLabels) : idxAddr callLabels l = idxAddr proveLabels l := by
  unfold idxAddr callLabels
  rw [List.idxOf_append_of_mem h]

end

end ProverAsm.Witness.CallLabels
