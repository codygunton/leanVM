module

public import ProverX64V3Clmul.Pool.FinishCall.States
public meta import ProverX64V3Clmul.Pool.FinishCall.States
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.FinishSite
import ProverAsm.Heavy

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk hA := run code (jumpTable code) headCuts 3625 headS
sym_walk hB := run code (jumpTable code) headCuts 3674 headS
sym_walk hC := run code (jumpTable code) headCuts 3713 headS
sym_walk hA64 := run code (jumpTable code) headCuts 3641 (afterDiv hA.S2)
sym_walk hB32 := run code (jumpTable code) headCuts 3712 (afterDiv hB.S0)
sym_walk hB64 := run code (jumpTable code) headCuts 3706 (afterDiv hB.S1)

public section

theorem hA_eq : run code (jumpTable code) headCuts 3625 headS = some
    [⟨[(cTopo, true)], hA.S0, .call ProverAsm.Runtime.topologyInitLabel 4447⟩,
     ⟨[(cT0, true), (cTopo, false)], hA.S1,
       .call "_RNvNtNtCskADBYZwJmSU_4core9panicking11panic_const23panic_const_div_by_zero" 5183⟩,
     ⟨[(cSmall, true), (cT0, false), (cTopo, false)], hA.S2, .stuck 3673⟩,
     ⟨[(cSmall, false), (cT0, false), (cTopo, false)], hA.S2, .stuck 3640⟩] := by
  rw [hA]; rfl

theorem hA_S2 : hA.S2.reg .rax = some LS ∧ hA.S2.reg .rcx = some tS ∧
    hA.S2.reg .rdx = some (.lit 0) ∧ hA.S2.reg .rsp = some (.ptr 0 8) ∧ hA.S2.mem = [] := by
  heavy_decide

theorem hA64_eq : run code (jumpTable code) headCuts 3641 (afterDiv hA.S2) = some
    [⟨[], hA64.S0, .at 3674⟩] := by
  rw [hA64]

theorem hA64_S0 : hA64.S0.reg .rsp = some (.ptr 0 8) ∧ hA64.S0.mem = [] := by heavy_decide

theorem hB_eq : run code (jumpTable code) headCuts 3674 headS = some
    [⟨[(cSmall2, true)], hB.S0, .stuck 3711⟩, ⟨[(cSmall2, false)], hB.S1, .stuck 3705⟩] := by
  rw [hB]; rfl

theorem hB_S0 : hB.S0.reg .rax = some (.un .trunc .W32 mS) ∧ hB.S0.reg .rdx = some (.lit 0) ∧
    hB.S0.reg .r15 = some wS ∧ hB.S0.reg .rsp = some (.ptr 0 8) ∧ hB.S0.mem = chainA := by
  heavy_decide

theorem hB_S1 : hB.S1.reg .rax = some mS ∧ hB.S1.reg .rdx = some (.lit 0) ∧
    hB.S1.reg .r15 = some wS ∧ hB.S1.reg .rsp = some (.ptr 0 8) ∧ hB.S1.mem = chainA := by
  heavy_decide

theorem hB32_eq : run code (jumpTable code) headCuts 3712 (afterDiv hB.S0) = some
    [⟨[], hB32.S0, .at 3713⟩] := by
  rw [hB32]

theorem hB64_eq : run code (jumpTable code) headCuts 3706 (afterDiv hB.S1) = some
    [⟨[], hB64.S0, .at 3713⟩] := by
  rw [hB64]

/-- At `L581`: RBX the task count, R15 the width, the chain's first words. -/
theorem hB32_S0 : hB32.S0.reg .rbx = some (.un .trunc .W32 (.var 0)) ∧
    hB32.S0.reg .r15 = some wS ∧ hB32.S0.reg .rsp = some (.ptr 0 8) ∧ hB32.S0.mem = chainA := by
  heavy_decide

theorem hB64_S0 : hB64.S0.reg .rbx = some (.var 0) ∧
    hB64.S0.reg .r15 = some wS ∧ hB64.S0.reg .rsp = some (.ptr 0 8) ∧ hB64.S0.mem = chainA := by
  heavy_decide

theorem hC_eq : run code (jumpTable code) headCuts 3713 headS = some
    [⟨[(cIn, true)], hC.S0, .call "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt" 5190⟩,
     ⟨[(cTopo, true), (cIn, false)], hC.S1, .call ProverAsm.Runtime.topologyInitLabel 4451⟩,
     ⟨[(cTopo, false), (cIn, false)], hC.S2, .at 3728⟩] := by
  rw [hC]; rfl

/-- At `L583`: the chain's last words, `IN_TASK` set, the registers but RAX kept. -/
theorem hC_S2 : hC.S2.reg .rsp = some (.ptr 0 8) ∧ hC.S2.mem = chainB ∧
    keepsAll hC.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] = true := by
  heavy_decide

end

end ProverX64V3Clmul.Pool.FinishCall
