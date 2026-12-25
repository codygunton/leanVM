module

public import ProverX64V3Clmul.Pool.FinishCall.States
public meta import ProverX64V3Clmul.Pool.FinishCall.States
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.FinishSite

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk hA := run code jt headCuts 3625 headS
sym_walk hB := run code jt headCuts 3674 headS
sym_walk hC := run code jt headCuts 3713 headS
sym_walk hA64 := run code jt headCuts 3641 (afterDiv hA.S2)
sym_walk hB32 := run code jt headCuts 3712 (afterDiv hB.S0)
sym_walk hB64 := run code jt headCuts 3706 (afterDiv hB.S1)

public section

/-- The registers the head keeps. -/
@[expose] def headKeep : List Reg64 := [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13]

theorem hA_eq : run code jt headCuts 3625 headS = some
    [⟨[(cTopo, true)], hA.S0, .at 4444⟩, ⟨[(cT0, true), (cTopo, false)], hA.S1, .at 5179⟩,
     ⟨[(cSmall, true), (cT0, false), (cTopo, false)], hA.S2, .stuck 3673⟩,
     ⟨[(cSmall, false), (cT0, false), (cTopo, false)], hA.S2, .stuck 3640⟩] := by
  rw [hA]; rfl

theorem hA_S2 : hA.S2.reg .rax = some LS ∧ hA.S2.reg .rcx = some tS ∧
    hA.S2.reg .rdx = some (.lit 0) ∧ hA.S2.reg .rsp = some (.ptr 0 8) ∧ hA.S2.mem = [] := by
  decide +kernel

theorem aD1 : (afterDiv hA.S2).reg .rsp = some (.ptr 0 8) ∧ (afterDiv hA.S2).mem = [] ∧
    keepsAll (afterDiv hA.S2) headKeep = true ∧ (afterDiv hA.S2).reg .rax = some (.var 0) ∧
    (afterDiv hA.S2).reg .rdx = some (.var 1) := by
  decide +kernel

theorem hA64_eq : run code jt headCuts 3641 (afterDiv hA.S2) = some
    [⟨[], hA64.S0, .at 3674⟩] := by
  rw [hA64]

theorem hA_keep : keepsAll hA.S2 headKeep = true := by decide +kernel

theorem hA64_S0 : hA64.S0.reg .rsp = some (.ptr 0 8) ∧ hA64.S0.mem = [] ∧
    hA64.S0.reg .rax = some (.var 0) ∧ hA64.S0.reg .rdx = some (.var 1) ∧
    keepsAll hA64.S0 headKeep = true := by
  decide +kernel

theorem hB_eq : run code jt headCuts 3674 headS = some
    [⟨[(cSmall2, true)], hB.S0, .stuck 3711⟩, ⟨[(cSmall2, false)], hB.S1, .stuck 3705⟩] := by
  rw [hB]; rfl

theorem hB_S0 : hB.S0.reg .rax = some (.un .trunc .W32 mS) ∧ hB.S0.reg .rdx = some (.lit 0) ∧
    hB.S0.reg .r15 = some wS ∧ hB.S0.reg .rsp = some (.ptr 0 8) ∧ hB.S0.mem = chainA := by
  decide +kernel

theorem hB_S1 : hB.S1.reg .rax = some mS ∧ hB.S1.reg .rdx = some (.lit 0) ∧
    hB.S1.reg .r15 = some wS ∧ hB.S1.reg .rsp = some (.ptr 0 8) ∧ hB.S1.mem = chainA := by
  decide +kernel

theorem hB32_eq : run code jt headCuts 3712 (afterDiv hB.S0) = some
    [⟨[], hB32.S0, .at 3713⟩] := by
  rw [hB32]

theorem hB64_eq : run code jt headCuts 3706 (afterDiv hB.S1) = some
    [⟨[], hB64.S0, .at 3713⟩] := by
  rw [hB64]

/-- At `L581`: RBX the task count, R15 the width, the chain's first words. -/
theorem hB32_S0 : hB32.S0.reg .rbx = some (.un .trunc .W32 (.var 0)) ∧
    hB32.S0.reg .r15 = some wS ∧ hB32.S0.reg .r14 = some mS ∧ hB32.S0.reg .rsp = some (.ptr 0 8) ∧ hB32.S0.mem = chainA ∧
    keepsAll hB32.S0 headKeep = true := by
  decide +kernel

theorem hB64_S0 : hB64.S0.reg .rbx = some (.var 0) ∧
    hB64.S0.reg .r15 = some wS ∧ hB64.S0.reg .r14 = some mS ∧ hB64.S0.reg .rsp = some (.ptr 0 8) ∧ hB64.S0.mem = chainA ∧
    keepsAll hB64.S0 headKeep = true := by
  decide +kernel

/-- The `div`s. -/
theorem div1_32 : Execute.SegmentsRun.code[3673]? = some (divDir .W32 .rcx) := by
  decide +kernel
theorem div1_64 : Execute.SegmentsRun.code[3640]? = some (divDir .W64 .rcx) := by
  decide +kernel
theorem div2_32 : Execute.SegmentsRun.code[3711]? = some (divDir .W32 .r15) := by
  decide +kernel
theorem div2_64 : Execute.SegmentsRun.code[3705]? = some (divDir .W64 .r15) := by
  decide +kernel

theorem hC_eq : run code jt headCuts 3713 headS = some
    [⟨[(cIn, true)], hC.S0, .at 5184⟩, ⟨[(cTopo, true), (cIn, false)], hC.S1, .at 4448⟩,
     ⟨[(cTopo, false), (cIn, false)], hC.S1, .at 3728⟩] := by
  rw [hC]; rfl

/-- At `L583`: the chain's last words, `IN_TASK` set, the registers but RAX kept. -/
theorem hC_S2 : hC.S1.reg .rsp = some (.ptr 0 8) ∧ hC.S1.mem = chainB ∧
    keepsAll hC.S1 (.rbx :: .r14 :: .r15 :: headKeep) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Pool.FinishCall
