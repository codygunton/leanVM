module

public import ProverX64V3Clmul.Execute.LoopEntryDef
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
public import ProverX64V3Clmul.Execute.SegRun.Top.HeldDef
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.SafeDef

/-!
# Part of `Keep` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Launch.Keep`:
`constRegs_pos`, `roData_pos`, `errConstRegions_pos`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

public section

section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem}

omit [Host] in
theorem roData_pos [Kraken.Labels] : ∀ r ∈ roData, 0 < r.2 := by
  intro r hr
  simp only [roData, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨q, hq, rfl⟩
  · rcases t with _ | _ | t <;> simp [jtSize]
  all_goals first
    | exact keccakRoLabels_pos q hq
    | exact Nat.succ_pos _

omit [Host] in
theorem constRegs_pos [Kraken.Labels] : ∀ r ∈ constRegs, 0 < r.2 := by
  intro r hr
  simp only [constRegs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨l, -, rfl⟩ | rfl | rfl | rfl <;> exact Nat.succ_pos _

omit [Host] in
theorem errConstRegions_pos [Kraken.Labels] : ∀ r ∈ errConstRegions, 0 < r.2 := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  simp only [errConsts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 5 exact Nat.succ_pos _
  · show 0 < ProverAsm.Runtime.fmtDigits.length
    rw [ProverAsm.Runtime.fmtDigits_length]
    exact Nat.succ_pos _
  · show 0 < ProverAsm.Runtime.strWriteVtBytes.length
    rw [ProverAsm.Runtime.strWriteVtBytes_length]
    exact Nat.succ_pos _

end

end

end ProverX64V3Clmul.Execute.SegRun.Top
