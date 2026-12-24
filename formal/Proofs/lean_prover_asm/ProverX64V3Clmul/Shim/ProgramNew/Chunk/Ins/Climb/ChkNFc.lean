module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk

/-!
# A level of the climb: the non-full parent's walks, lengths 9 to 10

One `decide +kernel` per parent index and length (a single one for all runs out of memory).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

set_option Elab.async false

@[expose] public section

theorem okNF_0_9 : okNF 0 9 = true := by decide +kernel
theorem okNF_1_9 : okNF 1 9 = true := by decide +kernel
theorem okNF_2_9 : okNF 2 9 = true := by decide +kernel
theorem okNF_3_9 : okNF 3 9 = true := by decide +kernel
theorem okNF_4_9 : okNF 4 9 = true := by decide +kernel
theorem okNF_5_9 : okNF 5 9 = true := by decide +kernel
theorem okNF_6_9 : okNF 6 9 = true := by decide +kernel
theorem okNF_7_9 : okNF 7 9 = true := by decide +kernel
theorem okNF_8_9 : okNF 8 9 = true := by decide +kernel
theorem okNF_9_9 : okNF 9 9 = true := by decide +kernel
theorem okNF_0_10 : okNF 0 10 = true := by decide +kernel
theorem okNF_1_10 : okNF 1 10 = true := by decide +kernel
theorem okNF_2_10 : okNF 2 10 = true := by decide +kernel
theorem okNF_3_10 : okNF 3 10 = true := by decide +kernel
theorem okNF_4_10 : okNF 4 10 = true := by decide +kernel
theorem okNF_5_10 : okNF 5 10 = true := by decide +kernel
theorem okNF_6_10 : okNF 6 10 = true := by decide +kernel
theorem okNF_7_10 : okNF 7 10 = true := by decide +kernel
theorem okNF_8_10 : okNF 8 10 = true := by decide +kernel
theorem okNF_9_10 : okNF 9 10 = true := by decide +kernel
theorem okNF_10_10 : okNF 10 10 = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
