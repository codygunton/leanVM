import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Ends
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: the blocks that write the run's words (x86-64)

Each `vN` is the block of the code from directive `N`, run by the symbolic executor.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)

/-- The start of a block that reads the output at 16(%rsp). -/
abbrev sO : SState := init [976, 32] [(.rsp, .ptr 0 0)] [] [] [(.load 0 16 8, 1, 0)]

/-- Three times the value of `a`. -/
abbrev tri (a : Sym) : Sym := .bin .add .W64 a (.bin .mul .W64 a (.lit 2))

/-- The number of the run's words, as the code computes it. -/
abbrev lenS : Sym := .bin .add .W64 (.lit 3) (.bin .add .W64 (.load 0 408 8) (tri (.load 0 384 8)))

theorem v120 : Runs (sl ec 120 10) sO fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(1, 16, 24)] = true ∧ noCall x = true ∧
    x = .cond (.or (.cmp .ult .W64 lenS (.load 1 8 8)) (.cmp .eq .W64 lenS (.load 1 8 8))) ".LLeanvmProverExecute_54" ∧ S'.mem = [⟨1, 16, 8, lenS⟩] ∧
    S'.reg .rax = some (.load 0 384 8) ∧ S'.reg .rcx = some lenS ∧ S'.reg .rdx = some (.load 0 408 8) ∧ S'.reg .rsi = some (tri (.load 0 384 8)) ∧ S'.reg .rdi = some (.load 0 16 8) := by
  decide +kernel

/-- The registers that the header's blocks use. -/
abbrev hdRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi]

theorem v253 : Runs (sl ec 253 3) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .ult .W64 (.reg .rcx) (.lit 3)) ".LLeanvmProverExecute_88" ∧ keepB s0 hdRegs S' = true := by
  decide +kernel

/-- The start of the header's block: the output at RDI, its buffer's first words. -/
abbrev sH : SState := init [976, 32, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] [] [] [(.load 1 0 8, 2, 0)]

theorem v256 : Runs (sl ec 256 10) sH fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(0, 8, 32), (2, 0, 24)] = true ∧ noCall x = true ∧
    x = .cond (.cmp .addC .W64 (.reg .rdx) (.reg .rsi)) ".LLeanvmProverExecute_89" ∧
    S'.mem = [⟨0, 24, 8, .reg .rdx⟩, ⟨2, 16, 8, .reg .rdx⟩, ⟨0, 8, 8, .load 1 0 8⟩, ⟨2, 8, 8, .reg .rax⟩, ⟨2, 0, 8, .load 0 640 8⟩] ∧ keepB sH [.rsi] S' = true := by
  decide +kernel

theorem v266 : Runs (sl ec 266 6) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(0, 16, 24)] = true ∧ noCall x = true ∧
    x = .cond (.cmp .ult .W64 (.reg .rsi) (.lit 3)) ".LLeanvmProverExecute_59" ∧ S'.mem = [⟨0, 16, 8, .reg .rsi⟩] ∧
    S'.reg .rdx = some (.bin .mulhi .W64 (.reg .rsi) (.lit 12297829382473034411)) := by
  decide +kernel

theorem v272 : Runs (sl ec 272 11) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.reg .rbx = some (.bin .add .W64 (.load 0 8 8) (.lit 24)) ∧
    S'.reg .rbp = some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.load 0 8 8) (.bin .mul .W64 (tri (.bin .shr .W64 (.reg .rdx) (.lit 1))) (.lit 8)))) ∧
    S'.reg .r12 = some (.lit 0) ∧ S'.reg .r13 = some (.ptr 0 64) ∧ S'.reg .r14 = some (.load 0 368 8) ∧ S'.reg .r15 = some (.load 0 376 8) := by
  decide +kernel

/-- The registers of the loop over the cells. -/
abbrev cellRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

theorem v283 : Runs (sl ec 283 5) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.reg .rdi = some (.reg .r13) ∧ S'.reg .rsi = some (.reg .r14) ∧ S'.reg .rdx = some (.reg .r15) ∧ S'.reg .rcx = some (.reg .r12) ∧ keepB s0 cellRegs S' = true := by
  decide +kernel

/-- The start of the block that writes a cell's words: the buffer at RBX, the frame 16-byte aligned. -/
abbrev sW : SState := init [976, 24] [(.rsp, .ptr 0 0), (.rbx, .ptr 1 0)] [] [alignFact 0 16]

theorem v289 : Runs (sl ec 289 8) sW fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(1, 0, 24)] = true ∧ noCall x = true ∧
    x = .cond (.not (.cmp .eq .W64 (.ptr 1 24) (.reg .rbp))) ".LLeanvmProverExecute_58" ∧ S'.mem = [⟨1, 16, 8, .load 0 80 8⟩, ⟨1, 8, 8, .load 0 72 8⟩, ⟨1, 0, 8, .load 0 64 8⟩] ∧
    S'.reg .rbx = some (.ptr 1 24) ∧ S'.reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1)) ∧ keepB sW [.rbp, .r13, .r14, .r15] S' = true := by
  decide +kernel

theorem v297 : Runs (sl ec 297 6) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 24 8)) (.lit 0)) ".LLeanvmProverExecute_80" ∧ S'.reg .r9 = some (.load 0 24 8) ∧ S'.reg .r10 = some (.load 0 16 8) ∧
    S'.reg .r14 = some (.load 0 400 8) := by
  decide +kernel

theorem vLabels : ec[253]? = some (.label ".LLeanvmProverExecute_54") ∧ ec[283]? = some (.label ".LLeanvmProverExecute_58") ∧ ec[297]? = some (.label ".LLeanvmProverExecute_59") ∧ ec[352]? = some (.label ".LLeanvmProverExecute_80") := by
  decide +kernel

/-! ## The copy of the reads, one word or four at a time -/

/-- A read's address, and the place of its word. -/
abbrev srcA : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .rdx) (.lit 4))
abbrev dstA : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdx) (.lit 8))

/-- The registers that the copy keeps. -/
abbrev copyRegs : List Reg64 := [.r9, .r10, .r14]

theorem v303 : Runs (sl ec 303 5) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .ult .W64 (.reg .r9) (.lit 4)) ".LLeanvmProverExecute_61" ∧ S'.reg .rax = some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.load 0 8 8) (.bin .mul .W64 (.reg .r10) (.lit 8)))) ∧ keepB s0 copyRegs S' = true := by
  decide +kernel

theorem v308 : Runs (sl ec 308 3) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.not (.cmp .ult .W64 (.reg .rax) (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r9) (.lit 4))))) ".LLeanvmProverExecute_65" ∧ keepB s0 (.rax :: copyRegs) S' = true := by
  decide +kernel

theorem v311 : Runs (sl ec 311 6) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    (∃ b, x = .cond b ".LLeanvmProverExecute_65") ∧ keepB s0 (.rax :: copyRegs) S' = true :=
  have h : Runs (sl ec 311 6) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
      x = .cond (.not (.cmp .ult .W64 (.reg .r14) (.bin .add .W64 (.lit 24) (.bin .add .W64 (.bin .add .W64 (.load 0 8 8) (.bin .mul .W64 (.reg .r10) (.lit 8))) (.bin .mul .W64 (.reg .r9) (.lit 8)))))) ".LLeanvmProverExecute_65" ∧
      keepB s0 (.rax :: copyRegs) S' = true := by decide +kernel
  let ⟨S', x, h, h1, h2, h3, h4, h5⟩ := h
  ⟨S', x, h, h1, h2, h3, ⟨_, h4⟩, h5⟩

theorem v317 : Runs (sl ec 317 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.reg .rcx = some (.lit 0) ∧ keepB s0 (.rax :: copyRegs) S' = true := by
  decide +kernel

theorem v319 : Runs (sl ec 319 5) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r9) (.lit 3)) (.lit 0)) ".LLeanvmProverExecute_77" ∧ S'.reg .rdx = some (.reg .rcx) ∧ S'.reg .rsi = some (.bin .and .W64 (.reg .r9) (.lit 3)) ∧ keepB s0 (.rax :: .rcx :: copyRegs) S' = true := by
  decide +kernel

theorem v324 : Runs (sl ec 324 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.reg .rdx = some (.reg .rcx) ∧ keepB s0 (.rsi :: .rax :: .rcx :: copyRegs) S' = true := by
  decide +kernel

/-- The start of the copy of one read, and of four. -/
abbrev s1 : SState := init [976, 4, 8] [(.rsp, .ptr 0 0)] [] [] [(srcA, 1, 0), (dstA, 2, 0)]
abbrev s4 : SState := init [976, 16, 32] [(.rsp, .ptr 0 0)] [] [] [(srcA, 1, 0), (dstA, 2, 24)]

theorem v326 : Runs (sl ec 326 6) s1 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(2, 0, 8)] = true ∧ noCall x = true ∧
    x = .cond (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rsi) (.lit 1)) (.lit 0))) ".LLeanvmProverExecute_76" ∧ S'.mem = [⟨2, 0, 8, .load 1 0 4⟩] ∧ S'.reg .rdx = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧
    S'.reg .rsi = some (.bin .sub .W64 (.reg .rsi) (.lit 1)) ∧ keepB s1 (.rax :: .rcx :: copyRegs) S' = true := by
  decide +kernel

theorem v332 : Runs (sl ec 332 4) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.and (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r9)) (.lit 18446744073709551612))) (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r9)) (.lit 18446744073709551612)))) ".LLeanvmProverExecute_80" ∧
    keepB s0 (.rdx :: copyRegs) S' = true := by
  decide +kernel

theorem v336 : Runs (sl ec 336 4) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.reg .rax = some (.bin .add .W64 (.lit 48) (.bin .add .W64 (.load 0 8 8) (.bin .mul .W64 (.reg .r10) (.lit 8)))) ∧ keepB s0 (.rdx :: copyRegs) S' = true := by
  decide +kernel

theorem v340 : Runs (sl ec 340 12) s4 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(2, 0, 32)] = true ∧ noCall x = true ∧
    x = .cond (.not (.cmp .eq .W64 (.reg .r9) (.bin .add .W64 (.lit 4) (.reg .rdx)))) ".LLeanvmProverExecute_79" ∧
    S'.mem = [⟨2, 24, 8, .load 1 12 4⟩, ⟨2, 16, 8, .load 1 8 4⟩, ⟨2, 8, 8, .load 1 4 4⟩, ⟨2, 0, 8, .load 1 0 4⟩] ∧ S'.reg .rdx = some (.bin .add .W64 (.lit 4) (.reg .rdx)) ∧ keepB s4 (.rax :: copyRegs) S' = true := by
  decide +kernel

theorem cLabels : ec[317]? = some (.label ".LLeanvmProverExecute_61") ∧ ec[319]? = some (.label ".LLeanvmProverExecute_74") ∧ ec[326]? = some (.label ".LLeanvmProverExecute_76") ∧ ec[332]? = some (.label ".LLeanvmProverExecute_77") ∧
    ec[340]? = some (.label ".LLeanvmProverExecute_79") ∧ ec[387]? = some (.label ".LLeanvmProverExecute_65") ∧ ec[393]? = some (.label ".LLeanvmProverExecute_67") ∧ ec[402]? = some (.label ".LLeanvmProverExecute_68") ∧
    ec[418]? = some (.label ".LLeanvmProverExecute_71") ∧ ec[424]? = some (.label ".LLeanvmProverExecute_72") := by
  decide +kernel

end ProverX64V3Clmul.Shim.ExecuteExit
