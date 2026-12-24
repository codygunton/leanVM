module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.ChkNFa
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.ChkNFb
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.ChkNFc
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk

/-!
# A level of the climb: the non-full parent's walks

`okNF_all`, from `ChkNFa`, `ChkNFb`, `ChkNFc`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

set_option Elab.async false

@[expose] public section

/-- **The non-full parent's walks pass**, for every length and index. -/
theorem okNF_all : ∀ n < 11, ∀ pi < n + 1, okNF pi n = true := by
  intro n hn pi hpi
  interval_cases n <;> interval_cases pi
  · exact okNF_0_0
  · exact okNF_0_1
  · exact okNF_1_1
  · exact okNF_0_2
  · exact okNF_1_2
  · exact okNF_2_2
  · exact okNF_0_3
  · exact okNF_1_3
  · exact okNF_2_3
  · exact okNF_3_3
  · exact okNF_0_4
  · exact okNF_1_4
  · exact okNF_2_4
  · exact okNF_3_4
  · exact okNF_4_4
  · exact okNF_0_5
  · exact okNF_1_5
  · exact okNF_2_5
  · exact okNF_3_5
  · exact okNF_4_5
  · exact okNF_5_5
  · exact okNF_0_6
  · exact okNF_1_6
  · exact okNF_2_6
  · exact okNF_3_6
  · exact okNF_4_6
  · exact okNF_5_6
  · exact okNF_6_6
  · exact okNF_0_7
  · exact okNF_1_7
  · exact okNF_2_7
  · exact okNF_3_7
  · exact okNF_4_7
  · exact okNF_5_7
  · exact okNF_6_7
  · exact okNF_7_7
  · exact okNF_0_8
  · exact okNF_1_8
  · exact okNF_2_8
  · exact okNF_3_8
  · exact okNF_4_8
  · exact okNF_5_8
  · exact okNF_6_8
  · exact okNF_7_8
  · exact okNF_8_8
  · exact okNF_0_9
  · exact okNF_1_9
  · exact okNF_2_9
  · exact okNF_3_9
  · exact okNF_4_9
  · exact okNF_5_9
  · exact okNF_6_9
  · exact okNF_7_9
  · exact okNF_8_9
  · exact okNF_9_9
  · exact okNF_0_10
  · exact okNF_1_10
  · exact okNF_2_10
  · exact okNF_3_10
  · exact okNF_4_10
  · exact okNF_5_10
  · exact okNF_6_10
  · exact okNF_7_10
  · exact okNF_8_10
  · exact okNF_9_10
  · exact okNF_10_10

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
