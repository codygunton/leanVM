module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk

/-!
# A level of the climb: the non-full parent's walks, lengths 0 to 5

One `decide +kernel` per parent index and length (a single one for all runs out of memory).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

set_option Elab.async false

@[expose] public section

theorem okNF_0_0 : okNF 0 0 = true := by decide +kernel
theorem okNF_0_1 : okNF 0 1 = true := by decide +kernel
theorem okNF_1_1 : okNF 1 1 = true := by decide +kernel
theorem okNF_0_2 : okNF 0 2 = true := by decide +kernel
theorem okNF_1_2 : okNF 1 2 = true := by decide +kernel
theorem okNF_2_2 : okNF 2 2 = true := by decide +kernel
theorem okNF_0_3 : okNF 0 3 = true := by decide +kernel
theorem okNF_1_3 : okNF 1 3 = true := by decide +kernel
theorem okNF_2_3 : okNF 2 3 = true := by decide +kernel
theorem okNF_3_3 : okNF 3 3 = true := by decide +kernel
theorem okNF_0_4 : okNF 0 4 = true := by decide +kernel
theorem okNF_1_4 : okNF 1 4 = true := by decide +kernel
theorem okNF_2_4 : okNF 2 4 = true := by decide +kernel
theorem okNF_3_4 : okNF 3 4 = true := by decide +kernel
theorem okNF_4_4 : okNF 4 4 = true := by decide +kernel
theorem okNF_0_5 : okNF 0 5 = true := by decide +kernel
theorem okNF_1_5 : okNF 1 5 = true := by decide +kernel
theorem okNF_2_5 : okNF 2 5 = true := by decide +kernel
theorem okNF_3_5 : okNF 3 5 = true := by decide +kernel
theorem okNF_4_5 : okNF 4 5 = true := by decide +kernel
theorem okNF_5_5 : okNF 5 5 = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
