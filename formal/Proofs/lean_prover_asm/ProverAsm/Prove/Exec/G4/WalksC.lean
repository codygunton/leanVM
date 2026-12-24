module

public import ProverAsm.Prove.Exec.G4.Cuts
public meta import ProverAsm.Prove.Exec.G4.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# G4's walks, part C: the spans and `w.columns()`, to the call of `prove_balance` (4566 to 4853)

One walk from each cut of `ProverAsm.Prove.Exec.G4.Cuts` in the part, and each leaf's edge check, in this module
(the kernel does not unfold another module's walk states).
-/

namespace ProverAsm.Prove.Exec.G4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

sym_walk w4566 := run code jt cuts c4566.i c4566.S
sym_walk w4570 := run code jt cuts c4570.i c4570.S
sym_walk w4599 := run code jt cuts c4599.i c4599.S
sym_walk w4614 := run code jt cuts c4614.i c4614.S
sym_walk w4617 := run code jt cuts c4617.i c4617.S
sym_walk w4625 := run code jt cuts c4625.i c4625.S
sym_walk w4628 := run code jt cuts c4628.i c4628.S
sym_walk w4712 := run code jt cuts c4712.i c4712.S
sym_walk w4737 := run code jt cuts c4737.i c4737.S
sym_walk w4795 := run code jt cuts c4795.i c4795.S
sym_walk w4820 := run code jt cuts c4820.i c4820.S

/-! ## The edge checks -/

/-- **`c4566`'s leaves**. -/
theorem w4566_ok :
    callOk2 [] [(.rax, 90)] [] c4566 c4570 11 w4566.S0 c4566.dirty [] [] = true := by
  decide +kernel

/-- **`c4570`'s leaves**; not here: a panic or failed allocation (back at 7415), a panic or failed allocation (back at 7878), a panic or failed allocation (back at 7885). -/
theorem w4570_ok :
    callOk2 [(61, rg w4570.S3 .rbx), (71, rg w4570.S3 .r12), (73, rg w4570.S3 .r14), (74, rg w4570.S3 .r15)] [(.rax, 60)] [] c4570 c4599 11 w4570.S3 c4570.dirty [] [] = true := by
  decide +kernel

/-- **`c4599`'s leaves**; not here: a panic or failed allocation (back at 7890). -/
theorem w4599_ok :
    edgeOk2 [(61, rg w4599.S1 .rbx), (66, rg w4599.S1 .rbp), (68, rg w4599.S1 .r9), (69, rg w4599.S1 .r10), (70, rg w4599.S1 .r11), (71, rg w4599.S1 .r12), (73, rg w4599.S1 .r14), (74, rg w4599.S1 .r15), (92, .bin .sub .W64 (rg w4599.S1 .r14) (.lit 16))] c4599 c4625 11 w4599.S1 c4599.dirty = true := by
  decide +kernel

/-- **`c4614`'s leaves**. -/
theorem w4614_ok :
    edgeOk2 [(61, rg w4614.S0 .rbx), (63, rg w4614.S0 .rdx), (64, rg w4614.S0 .rsi), (66, rg w4614.S0 .rbp), (68, rg w4614.S0 .r9), (69, rg w4614.S0 .r10), (70, rg w4614.S0 .r11), (71, rg w4614.S0 .r12), (73, rg w4614.S0 .r14), (74, rg w4614.S0 .r15), (92, .bin .sub .W64 (rg w4614.S0 .r10) (.lit 8))] c4614 c4617 11 w4614.S0 c4614.dirty = true := by
  decide +kernel

/-- **`c4617`'s leaves**. -/
theorem w4617_ok :
    edgeOk2 [(62, rg w4617.S0 .rcx), (63, rg w4617.S0 .rdx), (64, rg w4617.S0 .rsi), (67, rg w4617.S0 .r8), (68, rg w4617.S0 .r9)] c4617 c4853 11 w4617.S0 c4617.dirty = true ∧
    edgeOk2 [(60, rg w4617.S1 .rax), (62, rg w4617.S1 .rcx), (64, rg w4617.S1 .rsi), (65, rg w4617.S1 .rdi), (67, rg w4617.S1 .r8), (71, rg w4617.S1 .r12), (92, rg w4617.S1 .rsi), (93, .bin .sub .W64 (rg w4617.S1 .r8) (.lit 8))] c4617 c4820 11 w4617.S1 c4617.dirty = true ∧
    edgeOk2 [(60, rg w4617.S2 .rax), (62, rg w4617.S2 .rcx), (63, rg w4617.S2 .rdx), (64, rg w4617.S2 .rsi), (65, rg w4617.S2 .rdi), (67, rg w4617.S2 .r8), (68, rg w4617.S2 .r9), (71, rg w4617.S2 .r12), (92, rg w4617.S2 .r8), (93, rg w4617.S2 .rdi)] c4617 c4795 11 w4617.S2 c4617.dirty = true ∧
    edgeOk2 [(60, rg w4617.S3 .rax), (62, rg w4617.S3 .rcx), (63, rg w4617.S3 .rdx), (64, rg w4617.S3 .rsi), (65, rg w4617.S3 .rdi), (67, rg w4617.S3 .r8), (68, rg w4617.S3 .r9), (71, rg w4617.S3 .r12), (92, rg w4617.S3 .r8), (93, rg w4617.S3 .rdi)] c4617 c4795 11 w4617.S3 c4617.dirty = true ∧
    edgeOk2 [(60, rg w4617.S4 .rax), (62, rg w4617.S4 .rcx), (64, rg w4617.S4 .rsi), (65, rg w4617.S4 .rdi), (67, rg w4617.S4 .r8), (71, rg w4617.S4 .r12), (92, rg w4617.S4 .rsi), (93, .bin .sub .W64 (rg w4617.S4 .r8) (.lit 8))] c4617 c4820 11 w4617.S4 c4617.dirty = true ∧
    edgeOk2 [(60, rg w4617.S5 .rax), (61, rg w4617.S5 .rbx), (62, rg w4617.S5 .rcx), (64, rg w4617.S5 .rsi), (65, rg w4617.S5 .rdi), (67, rg w4617.S5 .r8), (70, rg w4617.S5 .r11), (71, rg w4617.S5 .r12), (92, rg w4617.S5 .rsi), (93, .bin .sub .W64 (rg w4617.S5 .r8) (.lit 8))] c4617 c4737 11 w4617.S5 c4617.dirty = true ∧
    edgeOk2 [(60, rg w4617.S6 .rax), (61, rg w4617.S6 .rbx), (62, rg w4617.S6 .rcx), (63, rg w4617.S6 .rdx), (64, rg w4617.S6 .rsi), (65, rg w4617.S6 .rdi), (67, rg w4617.S6 .r8), (68, rg w4617.S6 .r9), (70, rg w4617.S6 .r11), (71, rg w4617.S6 .r12), (92, rg w4617.S6 .r8), (93, rg w4617.S6 .rdi)] c4617 c4712 11 w4617.S6 c4617.dirty = true ∧
    edgeOk2 [(60, rg w4617.S7 .rax), (61, rg w4617.S7 .rbx), (62, rg w4617.S7 .rcx), (63, rg w4617.S7 .rdx), (64, rg w4617.S7 .rsi), (65, rg w4617.S7 .rdi), (67, rg w4617.S7 .r8), (68, rg w4617.S7 .r9), (70, rg w4617.S7 .r11), (71, rg w4617.S7 .r12), (92, rg w4617.S7 .r8), (93, rg w4617.S7 .rdi)] c4617 c4712 11 w4617.S7 c4617.dirty = true ∧
    edgeOk2 [(60, rg w4617.S8 .rax), (61, rg w4617.S8 .rbx), (62, rg w4617.S8 .rcx), (64, rg w4617.S8 .rsi), (65, rg w4617.S8 .rdi), (67, rg w4617.S8 .r8), (70, rg w4617.S8 .r11), (71, rg w4617.S8 .r12), (92, rg w4617.S8 .rsi), (93, .bin .sub .W64 (rg w4617.S8 .r8) (.lit 8))] c4617 c4737 11 w4617.S8 c4617.dirty = true ∧
    edgeOk2 [(61, rg w4617.S9 .rbx), (66, rg w4617.S9 .rbp), (68, rg w4617.S9 .r9), (69, rg w4617.S9 .r10), (70, rg w4617.S9 .r11), (71, rg w4617.S9 .r12), (73, rg w4617.S9 .r14), (74, rg w4617.S9 .r15), (92, .bin .sub .W64 (rg w4617.S9 .r14) (.lit 16))] c4617 c4625 11 w4617.S9 c4617.dirty = true := by
  decide +kernel

/-- **`c4625`'s leaves**; not here: a panic or failed allocation (back at 6842). -/
theorem w4625_ok :
    edgeOk2 [(61, rg w4625.S2 .rbx), (63, rg w4625.S2 .rdx), (64, rg w4625.S2 .rsi), (66, rg w4625.S2 .rbp), (68, rg w4625.S2 .r9), (69, rg w4625.S2 .r10), (70, rg w4625.S2 .r11), (71, rg w4625.S2 .r12), (73, rg w4625.S2 .r14), (74, rg w4625.S2 .r15), (92, .bin .sub .W64 (rg w4625.S2 .r10) (.lit 8))] c4625 c4617 11 w4625.S2 c4625.dirty = true ∧
    edgeOk2 [(61, rg w4625.S3 .rbx), (66, rg w4625.S3 .rbp), (68, rg w4625.S3 .r9), (69, rg w4625.S3 .r10), (70, rg w4625.S3 .r11), (71, rg w4625.S3 .r12), (73, rg w4625.S3 .r14), (74, rg w4625.S3 .r15), (92, .bin .sub .W64 (rg w4625.S3 .r14) (.lit 16))] c4625 c4628 11 w4625.S3 c4625.dirty = true ∧
    edgeOk2 [(61, rg w4625.S6 .rbx), (63, rg w4625.S6 .rdx), (64, rg w4625.S6 .rsi), (66, rg w4625.S6 .rbp), (68, rg w4625.S6 .r9), (69, rg w4625.S6 .r10), (70, rg w4625.S6 .r11), (71, rg w4625.S6 .r12), (73, rg w4625.S6 .r14), (74, rg w4625.S6 .r15), (92, .bin .sub .W64 (rg w4625.S6 .r10) (.lit 8))] c4625 c4617 11 w4625.S6 c4625.dirty = true ∧
    edgeOk2 [(61, rg w4625.S7 .rbx), (66, rg w4625.S7 .rbp), (68, rg w4625.S7 .r9), (69, rg w4625.S7 .r10), (70, rg w4625.S7 .r11), (71, rg w4625.S7 .r12), (73, rg w4625.S7 .r14), (74, rg w4625.S7 .r15), (92, .bin .sub .W64 (rg w4625.S7 .r14) (.lit 16))] c4625 c4628 11 w4625.S7 c4625.dirty = true := by
  decide +kernel

/-- **`c4628`'s leaves**; not here: a panic or failed allocation (back at 6842). -/
theorem w4628_ok :
    edgeOk2 [(61, rg w4628.S0 .rbx), (66, rg w4628.S0 .rbp), (68, rg w4628.S0 .r9), (69, rg w4628.S0 .r10), (70, rg w4628.S0 .r11), (71, rg w4628.S0 .r12), (73, rg w4628.S0 .r14), (74, rg w4628.S0 .r15), (92, .bin .sub .W64 (rg w4628.S0 .r10) (.lit 8))] c4628 c4614 11 w4628.S0 c4628.dirty = true ∧
    edgeOk2 [(61, rg w4628.S2 .rbx), (63, rg w4628.S2 .rdx), (64, rg w4628.S2 .rsi), (66, rg w4628.S2 .rbp), (68, rg w4628.S2 .r9), (69, rg w4628.S2 .r10), (70, rg w4628.S2 .r11), (71, rg w4628.S2 .r12), (73, rg w4628.S2 .r14), (74, rg w4628.S2 .r15), (92, .bin .sub .W64 (rg w4628.S2 .r10) (.lit 8))] c4628 c4617 11 w4628.S2 c4628.dirty = true := by
  decide +kernel

/-- **`c4712`'s leaves**. -/
theorem w4712_ok :
    edgeOk2 [(60, rg w4712.S0 .rax), (61, rg w4712.S0 .rbx), (62, rg w4712.S0 .rcx), (63, rg w4712.S0 .rdx), (64, rg w4712.S0 .rsi), (65, rg w4712.S0 .rdi), (67, rg w4712.S0 .r8), (68, rg w4712.S0 .r9), (70, rg w4712.S0 .r11), (71, rg w4712.S0 .r12), (92, rg w4712.S0 .r8), (93, rg w4712.S0 .rdi)] c4712 c4712 11 w4712.S0 c4712.dirty = true ∧
    edgeOk2 [(60, rg w4712.S1 .rax), (61, rg w4712.S1 .rbx), (62, rg w4712.S1 .rcx), (64, rg w4712.S1 .rsi), (65, rg w4712.S1 .rdi), (67, rg w4712.S1 .r8), (70, rg w4712.S1 .r11), (71, rg w4712.S1 .r12), (92, rg w4712.S1 .rsi), (93, .bin .sub .W64 (rg w4712.S1 .r8) (.lit 8))] c4712 c4737 11 w4712.S1 c4712.dirty = true := by
  decide +kernel

/-- **`c4737`'s leaves**; not here: a panic or failed allocation (back at 7541). -/
theorem w4737_ok :
    edgeOk2 [(60, rg w4737.S1 .rax), (61, rg w4737.S1 .rbx), (62, rg w4737.S1 .rcx), (64, rg w4737.S1 .rsi), (65, rg w4737.S1 .rdi), (67, rg w4737.S1 .r8), (70, rg w4737.S1 .r11), (71, rg w4737.S1 .r12), (92, rg w4737.S1 .rsi), (93, .bin .sub .W64 (rg w4737.S1 .r8) (.lit 8))] c4737 c4737 11 w4737.S1 c4737.dirty = true ∧
    edgeOk2 [(62, rg w4737.S2 .rcx), (63, rg w4737.S2 .rdx), (64, rg w4737.S2 .rsi), (67, rg w4737.S2 .r8), (68, rg w4737.S2 .r9)] c4737 c4853 11 w4737.S2 c4737.dirty = true ∧
    edgeOk2 [(60, rg w4737.S3 .rax), (62, rg w4737.S3 .rcx), (64, rg w4737.S3 .rsi), (65, rg w4737.S3 .rdi), (67, rg w4737.S3 .r8), (71, rg w4737.S3 .r12), (92, rg w4737.S3 .rsi), (93, .bin .sub .W64 (rg w4737.S3 .r8) (.lit 8))] c4737 c4820 11 w4737.S3 c4737.dirty = true ∧
    edgeOk2 [(60, rg w4737.S4 .rax), (62, rg w4737.S4 .rcx), (63, rg w4737.S4 .rdx), (64, rg w4737.S4 .rsi), (65, rg w4737.S4 .rdi), (67, rg w4737.S4 .r8), (68, rg w4737.S4 .r9), (71, rg w4737.S4 .r12), (92, rg w4737.S4 .r8), (93, rg w4737.S4 .rdi)] c4737 c4795 11 w4737.S4 c4737.dirty = true ∧
    edgeOk2 [(60, rg w4737.S5 .rax), (62, rg w4737.S5 .rcx), (63, rg w4737.S5 .rdx), (64, rg w4737.S5 .rsi), (65, rg w4737.S5 .rdi), (67, rg w4737.S5 .r8), (68, rg w4737.S5 .r9), (71, rg w4737.S5 .r12), (92, rg w4737.S5 .r8), (93, rg w4737.S5 .rdi)] c4737 c4795 11 w4737.S5 c4737.dirty = true ∧
    edgeOk2 [(60, rg w4737.S6 .rax), (62, rg w4737.S6 .rcx), (64, rg w4737.S6 .rsi), (65, rg w4737.S6 .rdi), (67, rg w4737.S6 .r8), (71, rg w4737.S6 .r12), (92, rg w4737.S6 .rsi), (93, .bin .sub .W64 (rg w4737.S6 .r8) (.lit 8))] c4737 c4820 11 w4737.S6 c4737.dirty = true := by
  decide +kernel

/-- **`c4795`'s leaves**. -/
theorem w4795_ok :
    edgeOk2 [(60, rg w4795.S0 .rax), (62, rg w4795.S0 .rcx), (63, rg w4795.S0 .rdx), (64, rg w4795.S0 .rsi), (65, rg w4795.S0 .rdi), (67, rg w4795.S0 .r8), (68, rg w4795.S0 .r9), (71, rg w4795.S0 .r12), (92, rg w4795.S0 .r8), (93, rg w4795.S0 .rdi)] c4795 c4795 11 w4795.S0 c4795.dirty = true ∧
    edgeOk2 [(60, rg w4795.S1 .rax), (62, rg w4795.S1 .rcx), (64, rg w4795.S1 .rsi), (65, rg w4795.S1 .rdi), (67, rg w4795.S1 .r8), (71, rg w4795.S1 .r12), (92, rg w4795.S1 .rsi), (93, .bin .sub .W64 (rg w4795.S1 .r8) (.lit 8))] c4795 c4820 11 w4795.S1 c4795.dirty = true := by
  decide +kernel

/-- **`c4820`'s leaves**; not here: a panic or failed allocation (back at 7541). -/
theorem w4820_ok :
    edgeOk2 [(60, rg w4820.S1 .rax), (62, rg w4820.S1 .rcx), (64, rg w4820.S1 .rsi), (65, rg w4820.S1 .rdi), (67, rg w4820.S1 .r8), (71, rg w4820.S1 .r12), (92, rg w4820.S1 .rsi), (93, .bin .sub .W64 (rg w4820.S1 .r8) (.lit 8))] c4820 c4820 11 w4820.S1 c4820.dirty = true ∧
    edgeOk2 [(62, rg w4820.S2 .rcx), (63, rg w4820.S2 .rdx), (64, rg w4820.S2 .rsi), (67, rg w4820.S2 .r8), (68, rg w4820.S2 .r9)] c4820 c4853 11 w4820.S2 c4820.dirty = true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G4
