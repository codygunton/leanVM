module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk

/-!
# A level of the climb: the non-full parent's walks, lengths 6 to 8

One `decide +kernel` per parent index and length (a single one for all runs out of memory).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

set_option Elab.async false

@[expose] public section

theorem okNF_0_6 : okNF 0 6 = true := by decide +kernel
theorem okNF_1_6 : okNF 1 6 = true := by decide +kernel
theorem okNF_2_6 : okNF 2 6 = true := by decide +kernel
theorem okNF_3_6 : okNF 3 6 = true := by decide +kernel
theorem okNF_4_6 : okNF 4 6 = true := by decide +kernel
theorem okNF_5_6 : okNF 5 6 = true := by decide +kernel
theorem okNF_6_6 : okNF 6 6 = true := by decide +kernel
theorem okNF_0_7 : okNF 0 7 = true := by decide +kernel
theorem okNF_1_7 : okNF 1 7 = true := by decide +kernel
theorem okNF_2_7 : okNF 2 7 = true := by decide +kernel
theorem okNF_3_7 : okNF 3 7 = true := by decide +kernel
theorem okNF_4_7 : okNF 4 7 = true := by decide +kernel
theorem okNF_5_7 : okNF 5 7 = true := by decide +kernel
theorem okNF_6_7 : okNF 6 7 = true := by decide +kernel
theorem okNF_7_7 : okNF 7 7 = true := by decide +kernel
theorem okNF_0_8 : okNF 0 8 = true := by decide +kernel
theorem okNF_1_8 : okNF 1 8 = true := by decide +kernel
theorem okNF_2_8 : okNF 2 8 = true := by decide +kernel
theorem okNF_3_8 : okNF 3 8 = true := by decide +kernel
theorem okNF_4_8 : okNF 4 8 = true := by decide +kernel
theorem okNF_5_8 : okNF 5 8 = true := by decide +kernel
theorem okNF_6_8 : okNF 6 8 = true := by decide +kernel
theorem okNF_7_8 : okNF 7 8 = true := by decide +kernel
theorem okNF_8_8 : okNF 8 8 = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
