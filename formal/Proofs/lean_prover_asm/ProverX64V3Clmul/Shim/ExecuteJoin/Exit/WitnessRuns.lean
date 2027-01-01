import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Areas
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: the blocks that free the witness (x86-64)

Each `wN` is the block of the code from directive `N`, run by the symbolic executor. Region 0 is the frame; region 1 is `free`'s GOT slot, the element of the witness, or the column.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Shim.ProveExec.Sites (callOk gotS regS)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)

/-- The start of a block of the frame alone. -/
abbrev s0 : SState := init [976] [(.rsp, .ptr 0 0)]

/-- The start of a block that reads `free`'s GOT slot. -/
abbrev sG : SState := init [976, 8] [(.rsp, .ptr 0 0)] [] [] [(.label "free@GOTPCREL", 1, 0)]

/-- The start of a block that reads the element of the witness at R12. -/
abbrev sE : SState := init [976, 48] [(.rsp, .ptr 0 0), (.r12, .ptr 1 0)]

/-- The start of a block that reads the column 8 bytes before RBX. -/
abbrev sC : SState := init [976, 24] [(.rsp, .ptr 0 0), (.rbx, .ptr 1 8)]

/-- The test of the word at `o` of region `r`. -/
abbrev zr (r o : Nat) : SBool := .cmp .eq .W64 (.load r o 8) (.lit 0)

/-- The element's address, as the code computes it. -/
abbrev elemOff : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 4)

theorem w68 : Runs (sl ec 68 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .cond (zr 0 8) ".LLeanvmProverExecute_20" ∧ S'.mem = [] := by
  decide +kernel

theorem w70 : Runs (sl ec 70 3) sG fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump ".LLeanvmProverExecute_10" ∧ S'.mem = [] ∧ S'.reg .r13 = some (.lit 0) ∧ S'.reg .rbp = some (.load 1 0 8) := by
  decide +kernel

theorem w73 : Runs (sl ec 73 4) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.load 0 8 8)) ".LLeanvmProverExecute_20" ∧ S'.mem = [] ∧ S'.reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧ keepB s0 [.rbp] S' = true := by
  decide +kernel

theorem w77 : Runs (sl ec 77 6) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.mem = [] ∧ S'.reg .rax = some elemOff ∧ S'.reg .rcx = some (.load 0 24 8) ∧ S'.reg .r12 = some (.bin .add .W64 (.load 0 24 8) elemOff) ∧ keepB s0 [.rbp, .r13] S' = true := by
  decide +kernel

/-- The start of the test of the name's capacity. -/
abbrev sN : SState := init [976, 48] [(.rsp, .ptr 0 0), (.r12, .ptr 1 0)] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .rax), 1, 0)]

theorem w83 : Runs (sl ec 83 2) sN fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (zr 1 0) ".LLeanvmProverExecute_12" ∧ S'.mem = [] ∧ keepB sN [.rbp, .r13, .r12] S' = true := by
  decide +kernel

theorem w85 : Runs (sl ec 85 1) sE fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.mem = [] ∧ S'.reg .rdi = some (.load 1 8 8) ∧ keepB sE [.rbp, .r13, .r12] S' = true := by
  decide +kernel

theorem w87 : Runs (sl ec 87 5) sE fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 40 8) (.load 1 40 8)) (.lit 0)) ".LLeanvmProverExecute_17" ∧ S'.mem = [] ∧ S'.reg .r15 = some (.load 1 32 8) ∧ S'.reg .r14 = some (.load 1 40 8) ∧
    keepB sE [.rbp, .r13, .r12] S' = true := by
  decide +kernel

theorem w92 : Runs (sl ec 92 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump ".LLeanvmProverExecute_15" ∧ S'.mem = [] ∧ S'.reg .rbx = some (.bin .add .W64 (.reg .r15) (.lit 8)) ∧ keepB s0 [.rbp, .r13, .r12, .r15, .r14] S' = true := by
  decide +kernel

theorem w95 : Runs (sl ec 95 4) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 1)) (.lit 0)) ".LLeanvmProverExecute_17" ∧ S'.mem = [] ∧ S'.reg .rbx = some (.bin .add .W64 (.lit 24) (.reg .rbx)) ∧
    S'.reg .r14 = some (.bin .sub .W64 (.reg .r14) (.lit 1)) ∧ keepB s0 [.rbp, .r13, .r12, .r15] S' = true := by
  decide +kernel

theorem w99 : Runs (sl ec 99 3) sC fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (zr 1 0) ".LLeanvmProverExecute_14" ∧ S'.mem = [] ∧ keepB sC [.rbp, .r13, .r12, .r15, .r14, .rbx] S' = true := by
  decide +kernel

theorem w102 : Runs (sl ec 102 1) sC fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.mem = [] ∧ S'.reg .rdi = some (.load 1 8 8) ∧ keepB sC [.rbp, .r13, .r12, .r15, .r14, .rbx] S' = true := by
  decide +kernel

theorem w104 : Runs (sl ec 104 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump ".LLeanvmProverExecute_14" ∧ S'.mem = [] ∧ keepB s0 [.rbp, .r13, .r12, .r15, .r14, .rbx] S' = true := by
  decide +kernel

theorem w106 : Runs (sl ec 106 3) sE fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (zr 1 24) ".LLeanvmProverExecute_9" ∧ S'.mem = [] ∧ keepB sE [.rbp, .r13, .r15] S' = true := by
  decide +kernel

theorem w109 : Runs (sl ec 109 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.mem = [] ∧ S'.reg .rdi = some (.reg .r15) ∧ keepB s0 [.rbp, .r13] S' = true := by
  decide +kernel

theorem w111 : Runs (sl ec 111 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump ".LLeanvmProverExecute_9" ∧ S'.mem = [] ∧ keepB s0 [.rbp, .r13] S' = true := by
  decide +kernel

theorem w115 : Runs (sl ec 115 3) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .cond (zr 0 32) ".LLeanvmProverExecute_22" ∧ S'.mem = [] := by
  decide +kernel

theorem w118 : Runs (sl ec 118 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.mem = [] ∧ S'.reg .rdi = some (.load 0 24 8) := by
  decide +kernel

/-- The calls of `free`. -/
theorem wCalls : (∀ i ∈ [86, 103, 110], callOk ec i (regS .rbp "free") "free" = true) ∧ callOk ec 119 (gotS "free@GOTPCREL" "free") "free" = true := by
  decide +kernel

/-- The labels. -/
theorem wLabels : ec[73]? = some (.label ".LLeanvmProverExecute_9") ∧ ec[77]? = some (.label ".LLeanvmProverExecute_10") ∧ ec[87]? = some (.label ".LLeanvmProverExecute_12") ∧ ec[95]? = some (.label ".LLeanvmProverExecute_14") ∧
    ec[99]? = some (.label ".LLeanvmProverExecute_15") ∧ ec[106]? = some (.label ".LLeanvmProverExecute_17") ∧ ec[115]? = some (.label ".LLeanvmProverExecute_20") ∧ ec[120]? = some (.label ".LLeanvmProverExecute_22") := by
  decide +kernel

end ProverX64V3Clmul.Shim.ExecuteExit
