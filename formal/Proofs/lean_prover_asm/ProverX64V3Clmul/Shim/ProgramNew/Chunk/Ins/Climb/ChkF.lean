module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk

/-!
# A level of the climb: the full parent's walks

One `decide +kernel` per parent index (a single one for all runs out of memory).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

set_option Elab.async false

@[expose] public section

theorem okF_0 : okF 0 = true := by decide +kernel
theorem okF_1 : okF 1 = true := by decide +kernel
theorem okF_2 : okF 2 = true := by decide +kernel
theorem okF_3 : okF 3 = true := by decide +kernel
theorem okF_4 : okF 4 = true := by decide +kernel
theorem okF_5 : okF 5 = true := by decide +kernel
theorem okF_6 : okF 6 = true := by decide +kernel
theorem okF_7 : okF 7 = true := by decide +kernel
theorem okF_8 : okF 8 = true := by decide +kernel
theorem okF_9 : okF 9 = true := by decide +kernel
theorem okF_10 : okF 10 = true := by decide +kernel
theorem okF_11 : okF 11 = true := by decide +kernel

/-- **The full parent's walks pass**, for every index. -/
theorem okF_all : ∀ pi < 12, okF pi = true := by
  intro pi h
  interval_cases pi
  · exact okF_0
  · exact okF_1
  · exact okF_2
  · exact okF_3
  · exact okF_4
  · exact okF_5
  · exact okF_6
  · exact okF_7
  · exact okF_8
  · exact okF_9
  · exact okF_10
  · exact okF_11

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
