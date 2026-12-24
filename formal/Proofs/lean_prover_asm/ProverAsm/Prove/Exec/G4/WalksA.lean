module

public import ProverAsm.Prove.Exec.G4.Cuts
public meta import ProverAsm.Prove.Exec.G4.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# G4's walks, part A: the claim's point, `tables()` and the loop over the tables (3748 to 4229)

One walk from each cut of `ProverAsm.Prove.Exec.G4.Cuts` in the part, and each leaf's edge check, in this module
(the kernel does not unfold another module's walk states).
-/

namespace ProverAsm.Prove.Exec.G4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

sym_walk w3748 := run code jt cuts c3748.i c3748.S
sym_walk w3756 := run code jt cuts c3756.i c3756.S
sym_walk w3769 := run code jt cuts c3769.i c3769.S
sym_walk w3784 := run code jt cuts c3784.i c3784.S
sym_walk w3801 := run code jt cuts c3801.i c3801.S
sym_walk w3827 := run code jt cuts c3827.i c3827.S
sym_walk w3839 := run code jt cuts c3839.i c3839.S
sym_walk w3844 := run code jt cuts c3844.i c3844.S
sym_walk w3867 := run code jt cuts c3867.i c3867.S
sym_walk w3898 := run code jt cuts c3898.i c3898.S
sym_walk w3914 := run code jt cuts c3914.i c3914.S
sym_walk w3924 := run code jt cuts c3924.i c3924.S
sym_walk w3936 := run code jt cuts c3936.i c3936.S
sym_walk w3948 := run code jt cuts c3948.i c3948.S
sym_walk w3976 := run code jt cuts c3976.i c3976.S
sym_walk w4007 := run code jt cuts c4007.i c4007.S
sym_walk w4024 := run code jt cuts c4024.i c4024.S
sym_walk w4049 := run code jt cuts c4049.i c4049.S
sym_walk w4055 := run code jt cuts c4055.i c4055.S
sym_walk w4058 := run code jt cuts c4058.i c4058.S
sym_walk w4064 := run code jt cuts c4064.i c4064.S
sym_walk w4084 := run code jt cuts c4084.i c4084.S
sym_walk w4093 := run code jt cuts c4093.i c4093.S
sym_walk w4100 := run code jt cuts c4100.i c4100.S
sym_walk w4106 := run code jt cuts c4106.i c4106.S
sym_walk w4110 := run code jt cuts c4110.i c4110.S
sym_walk w4121 := run code jt cuts c4121.i c4121.S
sym_walk w4146 := run code jt cuts c4146.i c4146.S
sym_walk w4175 := run code jt cuts c4175.i c4175.S
sym_walk w4191 := run code jt cuts c4191.i c4191.S
sym_walk w4207 := run code jt cuts c4207.i c4207.S
sym_walk w4211 := run code jt cuts c4211.i c4211.S
sym_walk w4217 := run code jt cuts c4217.i c4217.S
sym_walk w4221 := run code jt cuts c4221.i c4221.S
sym_walk w4223 := run code jt cuts c4223.i c4223.S

/-! ## The edge checks -/

/-- **`c3748`'s leaves**. -/
theorem w3748_ok :
    callOk2 [(61, rg w3748.S0 .rbx), (66, rg w3748.S0 .rbp)] [(.rax, 90)] [] c3748 c3756 11 w3748.S0 c3748.dirty [] [] = true := by
  decide +kernel

/-- **`c3756`'s leaves**; not here: a panic or failed allocation (back at 7239). -/
theorem w3756_ok :
    callOk2 [(61, rg w3756.S1 .rbx)] [(.rax, 91)] [] c3756 c3769 12 w3756.S1 c3756.dirty [] [] = true := by
  decide +kernel

/-- **`c3769`'s leaves**; not here: a panic or failed allocation (back at 7862). -/
theorem w3769_ok :
    callOk2 [(61, rg w3769.S1 .rbx), (72, rg w3769.S1 .r13)] [] [] c3769 c3784 11 w3769.S1 c3769.dirty [(0, 488, 512)] [] = true := by
  decide +kernel

/-- **`c3784`'s leaves**. -/
theorem w3784_ok :
    edgeOk2 [(65, rg w3784.S0 .rdi), (66, rg w3784.S0 .rbp), (71, rg w3784.S0 .r12), (73, rg w3784.S0 .r14)] c3784 c4223 11 w3784.S0 c3784.dirty = true ∧
    edgeOk2 [(60, rg w3784.S1 .rax), (66, rg w3784.S1 .rbp), (71, rg w3784.S1 .r12), (72, rg w3784.S1 .r13), (73, rg w3784.S1 .r14), (92, rg w3784.S1 .rax)] c3784 c3801 11 w3784.S1 c3784.dirty = true := by
  decide +kernel

/-- **`c3801`'s leaves**. -/
theorem w3801_ok :
    edgeOk2 [(65, rg w3801.S0 .rdi), (66, rg w3801.S0 .rbp), (71, rg w3801.S0 .r12), (73, rg w3801.S0 .r14)] c3801 c4223 11 w3801.S0 c3801.dirty = true ∧
    callOk2 [(61, rg w3801.S1 .rbx), (73, rg w3801.S1 .r14)] [] [] c3801 c3839 11 w3801.S1 c3801.dirty [(0, 1272, 1288)] [] = true ∧
    edgeOk2 [(66, rg w3801.S2 .rbp), (69, rg w3801.S2 .r10), (72, rg w3801.S2 .r13), (73, rg w3801.S2 .r14)] c3801 c3924 11 w3801.S2 c3801.dirty = true ∧
    edgeOk2 [(61, rg w3801.S3 .rbx), (66, rg w3801.S3 .rbp), (69, rg w3801.S3 .r10), (72, rg w3801.S3 .r13)] c3801 c3844 11 w3801.S3 c3801.dirty = true ∧
    edgeOk2 [(61, rg w3801.S3 .rbx), (66, rg w3801.S3 .rbp), (69, rg w3801.S3 .r10), (72, rg w3801.S3 .r13)] c3801 c3827 11 w3801.S3 c3801.dirty = true := by
  decide +kernel

/-- **`c3827`'s leaves**. -/
theorem w3827_ok :
    edgeOk2 [(60, rg w3827.S0 .rax), (62, rg w3827.S0 .rcx), (63, rg w3827.S0 .rdx), (64, rg w3827.S0 .rsi), (69, rg w3827.S0 .r10), (72, rg w3827.S0 .r13), (100, lane w3827.S0 .mm0 0), (101, lane w3827.S0 .mm0 1), (102, lane w3827.S0 .mm0 2), (103, lane w3827.S0 .mm0 3), (92, rg w3827.S0 .rdx)] c3827 c3914 11 w3827.S0 c3827.dirty = true := by
  decide +kernel

/-- **`c3839`'s leaves**. -/
theorem w3839_ok :
    edgeOk2 [(61, rg w3839.S0 .rbx), (66, rg w3839.S0 .rbp), (69, rg w3839.S0 .r10), (72, rg w3839.S0 .r13)] c3839 c3827 11 w3839.S0 c3839.dirty = true ∧
    edgeOk2 [(61, rg w3839.S0 .rbx), (66, rg w3839.S0 .rbp), (69, rg w3839.S0 .r10), (72, rg w3839.S0 .r13)] c3839 c3844 11 w3839.S0 c3839.dirty = true := by
  decide +kernel

/-- **`c3844`'s leaves**. -/
theorem w3844_ok :
    edgeOk2 [(60, rg w3844.S0 .rax), (61, rg w3844.S0 .rbx), (62, rg w3844.S0 .rcx), (63, rg w3844.S0 .rdx), (64, rg w3844.S0 .rsi), (65, rg w3844.S0 .rdi), (66, rg w3844.S0 .rbp), (67, rg w3844.S0 .r8), (69, rg w3844.S0 .r10), (72, rg w3844.S0 .r13), (100, lane w3844.S0 .mm0 0), (101, lane w3844.S0 .mm0 1), (102, lane w3844.S0 .mm0 2), (103, lane w3844.S0 .mm0 3), (92, .bin .sub .W64 (.bin .add .W64 (rg w3844.S0 .rdi) (rg w3844.S0 .r8)) (.lit 192))] c3844 c3867 11 w3844.S0 c3844.dirty = true ∧
    edgeOk2 [(60, rg w3844.S1 .rax), (61, rg w3844.S1 .rbx), (62, rg w3844.S1 .rcx), (63, rg w3844.S1 .rdx), (64, rg w3844.S1 .rsi), (65, rg w3844.S1 .rdi), (69, rg w3844.S1 .r10), (72, rg w3844.S1 .r13), (100, lane w3844.S1 .mm0 0), (101, lane w3844.S1 .mm0 1), (102, lane w3844.S1 .mm0 2), (103, lane w3844.S1 .mm0 3), (92, rg w3844.S1 .rdx)] c3844 c3898 11 w3844.S1 c3844.dirty = true := by
  decide +kernel

/-- **`c3867`'s leaves**. -/
theorem w3867_ok :
    edgeOk2 [(60, rg w3867.S0 .rax), (61, rg w3867.S0 .rbx), (62, rg w3867.S0 .rcx), (63, rg w3867.S0 .rdx), (64, rg w3867.S0 .rsi), (65, rg w3867.S0 .rdi), (66, rg w3867.S0 .rbp), (67, rg w3867.S0 .r8), (69, rg w3867.S0 .r10), (72, rg w3867.S0 .r13), (100, lane w3867.S0 .mm0 0), (101, lane w3867.S0 .mm0 1), (102, lane w3867.S0 .mm0 2), (103, lane w3867.S0 .mm0 3), (92, .bin .sub .W64 (.bin .add .W64 (rg w3867.S0 .rdi) (rg w3867.S0 .r8)) (.lit 192))] c3867 c3867 11 w3867.S0 c3867.dirty = true ∧
    edgeOk2 [(66, rg w3867.S1 .rbp), (69, rg w3867.S1 .r10), (72, rg w3867.S1 .r13), (73, rg w3867.S1 .r14)] c3867 c3924 11 w3867.S1 c3867.dirty = true ∧
    edgeOk2 [(60, rg w3867.S2 .rax), (62, rg w3867.S2 .rcx), (63, rg w3867.S2 .rdx), (64, rg w3867.S2 .rsi), (69, rg w3867.S2 .r10), (72, rg w3867.S2 .r13), (100, lane w3867.S2 .mm0 0), (101, lane w3867.S2 .mm0 1), (102, lane w3867.S2 .mm0 2), (103, lane w3867.S2 .mm0 3), (92, rg w3867.S2 .rdx)] c3867 c3914 11 w3867.S2 c3867.dirty = true ∧
    edgeOk2 [(60, rg w3867.S3 .rax), (61, rg w3867.S3 .rbx), (62, rg w3867.S3 .rcx), (63, rg w3867.S3 .rdx), (64, rg w3867.S3 .rsi), (65, rg w3867.S3 .rdi), (69, rg w3867.S3 .r10), (72, rg w3867.S3 .r13), (100, lane w3867.S3 .mm0 0), (101, lane w3867.S3 .mm0 1), (102, lane w3867.S3 .mm0 2), (103, lane w3867.S3 .mm0 3), (92, rg w3867.S3 .rdx)] c3867 c3898 11 w3867.S3 c3867.dirty = true := by
  decide +kernel

/-- **`c3898`'s leaves**. -/
theorem w3898_ok :
    edgeOk2 [(60, rg w3898.S0 .rax), (61, rg w3898.S0 .rbx), (62, rg w3898.S0 .rcx), (63, rg w3898.S0 .rdx), (64, rg w3898.S0 .rsi), (65, rg w3898.S0 .rdi), (69, rg w3898.S0 .r10), (72, rg w3898.S0 .r13), (100, lane w3898.S0 .mm0 0), (101, lane w3898.S0 .mm0 1), (102, lane w3898.S0 .mm0 2), (103, lane w3898.S0 .mm0 3), (92, rg w3898.S0 .rdx)] c3898 c3898 11 w3898.S0 c3898.dirty = true ∧
    edgeOk2 [(66, rg w3898.S1 .rbp), (69, rg w3898.S1 .r10), (72, rg w3898.S1 .r13), (73, rg w3898.S1 .r14)] c3898 c3924 11 w3898.S1 c3898.dirty = true ∧
    edgeOk2 [(60, rg w3898.S2 .rax), (62, rg w3898.S2 .rcx), (63, rg w3898.S2 .rdx), (64, rg w3898.S2 .rsi), (69, rg w3898.S2 .r10), (72, rg w3898.S2 .r13), (100, lane w3898.S2 .mm0 0), (101, lane w3898.S2 .mm0 1), (102, lane w3898.S2 .mm0 2), (103, lane w3898.S2 .mm0 3), (92, rg w3898.S2 .rdx)] c3898 c3914 11 w3898.S2 c3898.dirty = true := by
  decide +kernel

/-- **`c3914`'s leaves**. -/
theorem w3914_ok :
    edgeOk2 [(60, rg w3914.S0 .rax), (62, rg w3914.S0 .rcx), (63, rg w3914.S0 .rdx), (64, rg w3914.S0 .rsi), (69, rg w3914.S0 .r10), (72, rg w3914.S0 .r13), (100, lane w3914.S0 .mm0 0), (101, lane w3914.S0 .mm0 1), (102, lane w3914.S0 .mm0 2), (103, lane w3914.S0 .mm0 3), (92, rg w3914.S0 .rdx)] c3914 c3914 11 w3914.S0 c3914.dirty = true ∧
    edgeOk2 [(66, rg w3914.S1 .rbp), (69, rg w3914.S1 .r10), (72, rg w3914.S1 .r13), (73, rg w3914.S1 .r14)] c3914 c3924 11 w3914.S1 c3914.dirty = true := by
  decide +kernel

/-- **`c3924`'s leaves**. -/
theorem w3924_ok :
    callOk2 [(61, rg w3924.S0 .rbx), (66, rg w3924.S0 .rbp), (72, rg w3924.S0 .r13), (74, rg w3924.S0 .r15)] [] [] c3924 c3948 11 w3924.S0 c3924.dirty [(0, 1720, 1736)] [] = true ∧
    edgeOk2 [(66, rg w3924.S1 .rbp), (71, rg w3924.S1 .r12), (72, rg w3924.S1 .r13)] c3924 c4093 11 w3924.S1 c3924.dirty = true ∧
    edgeOk2 [(61, rg w3924.S2 .rbx), (66, rg w3924.S2 .rbp), (71, rg w3924.S2 .r12), (72, rg w3924.S2 .r13), (73, rg w3924.S2 .r14), (74, rg w3924.S2 .r15), (92, .bin .sub .W64 (rg w3924.S2 .rbp) (.lit 16))] c3924 c4064 11 w3924.S2 c3924.dirty = true ∧
    edgeOk2 [(60, rg w3924.S3 .rax), (61, rg w3924.S3 .rbx), (62, rg w3924.S3 .rcx), (63, rg w3924.S3 .rdx), (64, rg w3924.S3 .rsi), (65, rg w3924.S3 .rdi), (66, rg w3924.S3 .rbp), (67, rg w3924.S3 .r8), (68, rg w3924.S3 .r9), (69, rg w3924.S3 .r10), (72, rg w3924.S3 .r13), (73, rg w3924.S3 .r14), (100, lane w3924.S3 .mm0 0), (101, lane w3924.S3 .mm0 1), (102, lane w3924.S3 .mm0 2), (103, lane w3924.S3 .mm0 3), (92, .bin .sub .W64 (.bin .add .W64 (rg w3924.S3 .r8) (rg w3924.S3 .r9)) (.lit 192))] c3924 c3976 11 w3924.S3 c3924.dirty = true ∧
    edgeOk2 [(60, rg w3924.S4 .rax), (61, rg w3924.S4 .rbx), (62, rg w3924.S4 .rcx), (63, rg w3924.S4 .rdx), (64, rg w3924.S4 .rsi), (65, rg w3924.S4 .rdi), (66, rg w3924.S4 .rbp), (67, rg w3924.S4 .r8), (69, rg w3924.S4 .r10), (72, rg w3924.S4 .r13), (100, lane w3924.S4 .mm0 0), (101, lane w3924.S4 .mm0 1), (102, lane w3924.S4 .mm0 2), (103, lane w3924.S4 .mm0 3), (92, rg w3924.S4 .rsi)] c3924 c4007 11 w3924.S4 c3924.dirty = true ∧
    edgeOk2 [(60, rg w3924.S5 .rax), (61, rg w3924.S5 .rbx), (66, rg w3924.S5 .rbp), (69, rg w3924.S5 .r10), (72, rg w3924.S5 .r13), (73, rg w3924.S5 .r14)] c3924 c3936 11 w3924.S5 c3924.dirty = true := by
  decide +kernel

/-- **`c3936`'s leaves**. -/
theorem w3936_ok :
    edgeOk2 [(60, rg w3936.S0 .rax), (62, rg w3936.S0 .rcx), (63, rg w3936.S0 .rdx), (64, rg w3936.S0 .rsi), (66, rg w3936.S0 .rbp), (69, rg w3936.S0 .r10), (72, rg w3936.S0 .r13), (100, lane w3936.S0 .mm0 0), (101, lane w3936.S0 .mm0 1), (102, lane w3936.S0 .mm0 2), (103, lane w3936.S0 .mm0 3), (92, rg w3936.S0 .rax)] c3936 c4024 11 w3936.S0 c3936.dirty = true := by
  decide +kernel

/-- **`c3948`'s leaves**. -/
theorem w3948_ok :
    edgeOk2 [(60, rg w3948.S0 .rax), (61, rg w3948.S0 .rbx), (66, rg w3948.S0 .rbp), (69, rg w3948.S0 .r10), (72, rg w3948.S0 .r13), (73, rg w3948.S0 .r14)] c3948 c3936 11 w3948.S0 c3948.dirty = true ∧
    edgeOk2 [(60, rg w3948.S1 .rax), (61, rg w3948.S1 .rbx), (62, rg w3948.S1 .rcx), (63, rg w3948.S1 .rdx), (64, rg w3948.S1 .rsi), (65, rg w3948.S1 .rdi), (66, rg w3948.S1 .rbp), (67, rg w3948.S1 .r8), (68, rg w3948.S1 .r9), (69, rg w3948.S1 .r10), (72, rg w3948.S1 .r13), (73, rg w3948.S1 .r14), (100, lane w3948.S1 .mm0 0), (101, lane w3948.S1 .mm0 1), (102, lane w3948.S1 .mm0 2), (103, lane w3948.S1 .mm0 3), (92, .bin .sub .W64 (.bin .add .W64 (rg w3948.S1 .r8) (rg w3948.S1 .r9)) (.lit 192))] c3948 c3976 11 w3948.S1 c3948.dirty = true ∧
    edgeOk2 [(60, rg w3948.S2 .rax), (61, rg w3948.S2 .rbx), (62, rg w3948.S2 .rcx), (63, rg w3948.S2 .rdx), (64, rg w3948.S2 .rsi), (65, rg w3948.S2 .rdi), (66, rg w3948.S2 .rbp), (67, rg w3948.S2 .r8), (69, rg w3948.S2 .r10), (72, rg w3948.S2 .r13), (100, lane w3948.S2 .mm0 0), (101, lane w3948.S2 .mm0 1), (102, lane w3948.S2 .mm0 2), (103, lane w3948.S2 .mm0 3), (92, rg w3948.S2 .rsi)] c3948 c4007 11 w3948.S2 c3948.dirty = true := by
  decide +kernel

/-- **`c3976`'s leaves**. -/
theorem w3976_ok :
    edgeOk2 [(60, rg w3976.S0 .rax), (61, rg w3976.S0 .rbx), (62, rg w3976.S0 .rcx), (63, rg w3976.S0 .rdx), (64, rg w3976.S0 .rsi), (65, rg w3976.S0 .rdi), (66, rg w3976.S0 .rbp), (67, rg w3976.S0 .r8), (68, rg w3976.S0 .r9), (69, rg w3976.S0 .r10), (72, rg w3976.S0 .r13), (73, rg w3976.S0 .r14), (100, lane w3976.S0 .mm0 0), (101, lane w3976.S0 .mm0 1), (102, lane w3976.S0 .mm0 2), (103, lane w3976.S0 .mm0 3), (92, .bin .sub .W64 (.bin .add .W64 (rg w3976.S0 .r8) (rg w3976.S0 .r9)) (.lit 192))] c3976 c3976 11 w3976.S0 c3976.dirty = true ∧
    edgeOk2 [(66, rg w3976.S1 .rbp), (71, rg w3976.S1 .r12), (72, rg w3976.S1 .r13)] c3976 c4093 11 w3976.S1 c3976.dirty = true ∧
    edgeOk2 [(61, rg w3976.S2 .rbx), (66, rg w3976.S2 .rbp), (71, rg w3976.S2 .r12), (72, rg w3976.S2 .r13), (73, rg w3976.S2 .r14), (74, rg w3976.S2 .r15), (92, .bin .sub .W64 (rg w3976.S2 .rbp) (.lit 16))] c3976 c4064 11 w3976.S2 c3976.dirty = true ∧
    edgeOk2 [(60, rg w3976.S3 .rax), (62, rg w3976.S3 .rcx), (63, rg w3976.S3 .rdx), (64, rg w3976.S3 .rsi), (66, rg w3976.S3 .rbp), (69, rg w3976.S3 .r10), (72, rg w3976.S3 .r13), (100, lane w3976.S3 .mm0 0), (101, lane w3976.S3 .mm0 1), (102, lane w3976.S3 .mm0 2), (103, lane w3976.S3 .mm0 3), (92, rg w3976.S3 .rax)] c3976 c4024 11 w3976.S3 c3976.dirty = true ∧
    edgeOk2 [(60, rg w3976.S4 .rax), (61, rg w3976.S4 .rbx), (62, rg w3976.S4 .rcx), (63, rg w3976.S4 .rdx), (64, rg w3976.S4 .rsi), (65, rg w3976.S4 .rdi), (66, rg w3976.S4 .rbp), (67, rg w3976.S4 .r8), (69, rg w3976.S4 .r10), (72, rg w3976.S4 .r13), (100, lane w3976.S4 .mm0 0), (101, lane w3976.S4 .mm0 1), (102, lane w3976.S4 .mm0 2), (103, lane w3976.S4 .mm0 3), (92, rg w3976.S4 .rsi)] c3976 c4007 11 w3976.S4 c3976.dirty = true := by
  decide +kernel

/-- **`c4007`'s leaves**. -/
theorem w4007_ok :
    edgeOk2 [(60, rg w4007.S0 .rax), (61, rg w4007.S0 .rbx), (62, rg w4007.S0 .rcx), (63, rg w4007.S0 .rdx), (64, rg w4007.S0 .rsi), (65, rg w4007.S0 .rdi), (66, rg w4007.S0 .rbp), (67, rg w4007.S0 .r8), (69, rg w4007.S0 .r10), (72, rg w4007.S0 .r13), (100, lane w4007.S0 .mm0 0), (101, lane w4007.S0 .mm0 1), (102, lane w4007.S0 .mm0 2), (103, lane w4007.S0 .mm0 3), (92, rg w4007.S0 .rsi)] c4007 c4007 11 w4007.S0 c4007.dirty = true ∧
    edgeOk2 [(66, rg w4007.S1 .rbp), (71, rg w4007.S1 .r12), (72, rg w4007.S1 .r13)] c4007 c4093 11 w4007.S1 c4007.dirty = true ∧
    edgeOk2 [(61, rg w4007.S2 .rbx), (66, rg w4007.S2 .rbp), (71, rg w4007.S2 .r12), (72, rg w4007.S2 .r13), (73, rg w4007.S2 .r14), (74, rg w4007.S2 .r15), (92, .bin .sub .W64 (rg w4007.S2 .rbp) (.lit 16))] c4007 c4064 11 w4007.S2 c4007.dirty = true ∧
    edgeOk2 [(60, rg w4007.S3 .rax), (62, rg w4007.S3 .rcx), (63, rg w4007.S3 .rdx), (64, rg w4007.S3 .rsi), (66, rg w4007.S3 .rbp), (69, rg w4007.S3 .r10), (72, rg w4007.S3 .r13), (100, lane w4007.S3 .mm0 0), (101, lane w4007.S3 .mm0 1), (102, lane w4007.S3 .mm0 2), (103, lane w4007.S3 .mm0 3), (92, rg w4007.S3 .rax)] c4007 c4024 11 w4007.S3 c4007.dirty = true := by
  decide +kernel

/-- **`c4024`'s leaves**. -/
theorem w4024_ok :
    edgeOk2 [(60, rg w4024.S0 .rax), (62, rg w4024.S0 .rcx), (63, rg w4024.S0 .rdx), (64, rg w4024.S0 .rsi), (66, rg w4024.S0 .rbp), (69, rg w4024.S0 .r10), (72, rg w4024.S0 .r13), (100, lane w4024.S0 .mm0 0), (101, lane w4024.S0 .mm0 1), (102, lane w4024.S0 .mm0 2), (103, lane w4024.S0 .mm0 3), (92, rg w4024.S0 .rax)] c4024 c4024 11 w4024.S0 c4024.dirty = true ∧
    edgeOk2 [(66, rg w4024.S1 .rbp), (71, rg w4024.S1 .r12), (72, rg w4024.S1 .r13)] c4024 c4093 11 w4024.S1 c4024.dirty = true ∧
    edgeOk2 [(61, rg w4024.S2 .rbx), (66, rg w4024.S2 .rbp), (71, rg w4024.S2 .r12), (72, rg w4024.S2 .r13), (73, rg w4024.S2 .r14), (74, rg w4024.S2 .r15), (92, .bin .sub .W64 (rg w4024.S2 .rbp) (.lit 16))] c4024 c4064 11 w4024.S2 c4024.dirty = true := by
  decide +kernel

/-- **`c4049`'s leaves**. -/
theorem w4049_ok :
    callOk2 [(61, rg w4049.S0 .rbx), (66, rg w4049.S0 .rbp), (71, rg w4049.S0 .r12), (72, rg w4049.S0 .r13), (73, rg w4049.S0 .r14), (74, rg w4049.S0 .r15)] [(.rax, 60)] [] c4049 c4055 11 w4049.S0 c4049.dirty [] [] = true := by
  decide +kernel

/-- **`c4055`'s leaves**. -/
theorem w4055_ok :
    edgeOk2 [(61, rg w4055.S0 .rbx), (62, rg w4055.S0 .rcx), (66, rg w4055.S0 .rbp), (71, rg w4055.S0 .r12), (72, rg w4055.S0 .r13), (73, rg w4055.S0 .r14), (74, rg w4055.S0 .r15)] c4055 c4058 11 w4055.S0 c4055.dirty = true := by
  decide +kernel

/-- **`c4058`'s leaves**. -/
theorem w4058_ok :
    callOk2 [(61, rg w4058.S0 .rbx), (71, rg w4058.S0 .r12), (72, rg w4058.S0 .r13), (74, rg w4058.S0 .r15)] [] [] c4058 c4121 11 w4058.S0 c4058.dirty [(0, 328, 344)] [] = true ∧
    edgeOk2 [(61, rg w4058.S1 .rbx), (66, rg w4058.S1 .rbp), (71, rg w4058.S1 .r12), (72, rg w4058.S1 .r13), (74, rg w4058.S1 .r15), (92, .bin .sub .W64 (rg w4058.S1 .rbx) (.lit 8))] c4058 c4211 11 w4058.S1 c4058.dirty = true ∧
    edgeOk2 [(60, rg w4058.S2 .rax), (61, rg w4058.S2 .rbx), (62, rg w4058.S2 .rcx), (63, rg w4058.S2 .rdx), (64, rg w4058.S2 .rsi), (65, rg w4058.S2 .rdi), (66, rg w4058.S2 .rbp), (67, rg w4058.S2 .r8), (68, rg w4058.S2 .r9), (72, rg w4058.S2 .r13), (74, rg w4058.S2 .r15), (100, lane w4058.S2 .mm0 0), (101, lane w4058.S2 .mm0 1), (102, lane w4058.S2 .mm0 2), (103, lane w4058.S2 .mm0 3), (104, lane w4058.S2 .mm1 0), (105, lane w4058.S2 .mm1 1), (106, lane w4058.S2 .mm1 2), (107, lane w4058.S2 .mm1 3), (92, .bin .sub .W64 (rg w4058.S2 .r8) (.lit 192))] c4058 c4146 11 w4058.S2 c4058.dirty = true ∧
    edgeOk2 [(60, rg w4058.S3 .rax), (61, rg w4058.S3 .rbx), (62, rg w4058.S3 .rcx), (63, rg w4058.S3 .rdx), (65, rg w4058.S3 .rdi), (66, rg w4058.S3 .rbp), (67, rg w4058.S3 .r8), (68, rg w4058.S3 .r9), (72, rg w4058.S3 .r13), (74, rg w4058.S3 .r15), (100, lane w4058.S3 .mm0 0), (101, lane w4058.S3 .mm0 1), (102, lane w4058.S3 .mm0 2), (103, lane w4058.S3 .mm0 3), (104, lane w4058.S3 .mm1 0), (105, lane w4058.S3 .mm1 1), (106, lane w4058.S3 .mm1 2), (107, lane w4058.S3 .mm1 3), (92, rg w4058.S3 .rdi)] c4058 c4175 11 w4058.S3 c4058.dirty = true ∧
    edgeOk2 [(60, rg w4058.S4 .rax), (61, rg w4058.S4 .rbx), (64, rg w4058.S4 .rsi), (66, rg w4058.S4 .rbp), (72, rg w4058.S4 .r13), (74, rg w4058.S4 .r15), (100, lane w4058.S4 .mm0 0), (101, lane w4058.S4 .mm0 1), (102, lane w4058.S4 .mm0 2), (103, lane w4058.S4 .mm0 3)] c4058 c4084 11 w4058.S4 c4058.dirty = true ∧
    edgeOk2 [(61, rg w4058.S5 .rbx), (66, rg w4058.S5 .rbp), (71, rg w4058.S5 .r12), (72, rg w4058.S5 .r13), (73, rg w4058.S5 .r14), (74, rg w4058.S5 .r15), (92, .bin .sub .W64 (rg w4058.S5 .rbp) (.lit 16))] c4058 c4064 11 w4058.S5 c4058.dirty = true := by
  decide +kernel

/-- **`c4064`'s leaves**. -/
theorem w4064_ok :
    edgeOk2 [(61, rg w4064.S0 .rbx), (66, rg w4064.S0 .rbp), (71, rg w4064.S0 .r12), (72, rg w4064.S0 .r13), (73, rg w4064.S0 .r14), (74, rg w4064.S0 .r15), (92, .bin .sub .W64 (rg w4064.S0 .rbp) (.lit 16))] c4064 c4049 11 w4064.S0 c4064.dirty = true ∧
    edgeOk2 [(61, rg w4064.S1 .rbx), (62, rg w4064.S1 .rcx), (66, rg w4064.S1 .rbp), (71, rg w4064.S1 .r12), (72, rg w4064.S1 .r13), (73, rg w4064.S1 .r14), (74, rg w4064.S1 .r15)] c4064 c4058 11 w4064.S1 c4064.dirty = true := by
  decide +kernel

/-- **`c4084`'s leaves**. -/
theorem w4084_ok :
    edgeOk2 [(60, rg w4084.S0 .rax), (62, rg w4084.S0 .rcx), (63, rg w4084.S0 .rdx), (64, rg w4084.S0 .rsi), (66, rg w4084.S0 .rbp), (72, rg w4084.S0 .r13), (74, rg w4084.S0 .r15), (100, lane w4084.S0 .mm0 0), (101, lane w4084.S0 .mm0 1), (102, lane w4084.S0 .mm0 2), (103, lane w4084.S0 .mm0 3), (92, rg w4084.S0 .rax)] c4084 c4191 11 w4084.S0 c4084.dirty = true := by
  decide +kernel

/-- **`c4093`'s leaves**. -/
theorem w4093_ok :
    edgeOk2 [(61, rg w4093.S0 .rbx), (66, rg w4093.S0 .rbp), (71, rg w4093.S0 .r12), (72, rg w4093.S0 .r13)] c4093 c4100 11 w4093.S0 c4093.dirty = true ∧
    callOk2 [(61, rg w4093.S1 .rbx), (66, rg w4093.S1 .rbp), (71, rg w4093.S1 .r12), (72, rg w4093.S1 .r13)] [] [] c4093 c4100 11 w4093.S1 c4093.dirty [] [] = true := by
  decide +kernel

/-- **`c4100`'s leaves**. -/
theorem w4100_ok :
    edgeOk2 [(61, rg w4100.S0 .rbx), (66, rg w4100.S0 .rbp), (71, rg w4100.S0 .r12), (72, rg w4100.S0 .r13)] c4100 c4106 11 w4100.S0 c4100.dirty = true ∧
    callOk2 [(61, rg w4100.S1 .rbx), (66, rg w4100.S1 .rbp), (71, rg w4100.S1 .r12), (72, rg w4100.S1 .r13)] [] [] c4100 c4106 11 w4100.S1 c4100.dirty [] [] = true := by
  decide +kernel

/-- **`c4106`'s leaves**. -/
theorem w4106_ok :
    callOk2 [(61, rg w4106.S0 .rbx), (66, rg w4106.S0 .rbp), (71, rg w4106.S0 .r12), (72, rg w4106.S0 .r13)] [] [] c4106 c4110 11 w4106.S0 c4106.dirty [] [] = true := by
  decide +kernel

/-- **`c4110`'s leaves**. -/
theorem w4110_ok :
    edgeOk2 [(60, rg w4110.S0 .rax), (66, rg w4110.S0 .rbp), (71, rg w4110.S0 .r12), (72, rg w4110.S0 .r13), (73, rg w4110.S0 .r14), (92, rg w4110.S0 .rax)] c4110 c3801 11 w4110.S0 c4110.dirty = true ∧
    edgeOk2 [(66, rg w4110.S0 .rbp), (71, rg w4110.S0 .r12), (73, rg w4110.S0 .r14)] c4110 c4221 11 w4110.S0 c4110.dirty = true := by
  decide +kernel

/-- **`c4121`'s leaves**. -/
theorem w4121_ok :
    edgeOk2 [(60, rg w4121.S0 .rax), (61, rg w4121.S0 .rbx), (64, rg w4121.S0 .rsi), (66, rg w4121.S0 .rbp), (72, rg w4121.S0 .r13), (74, rg w4121.S0 .r15), (100, lane w4121.S0 .mm0 0), (101, lane w4121.S0 .mm0 1), (102, lane w4121.S0 .mm0 2), (103, lane w4121.S0 .mm0 3)] c4121 c4084 11 w4121.S0 c4121.dirty = true ∧
    edgeOk2 [(60, rg w4121.S1 .rax), (61, rg w4121.S1 .rbx), (62, rg w4121.S1 .rcx), (63, rg w4121.S1 .rdx), (64, rg w4121.S1 .rsi), (65, rg w4121.S1 .rdi), (66, rg w4121.S1 .rbp), (67, rg w4121.S1 .r8), (68, rg w4121.S1 .r9), (72, rg w4121.S1 .r13), (74, rg w4121.S1 .r15), (100, lane w4121.S1 .mm0 0), (101, lane w4121.S1 .mm0 1), (102, lane w4121.S1 .mm0 2), (103, lane w4121.S1 .mm0 3), (104, lane w4121.S1 .mm1 0), (105, lane w4121.S1 .mm1 1), (106, lane w4121.S1 .mm1 2), (107, lane w4121.S1 .mm1 3), (92, .bin .sub .W64 (rg w4121.S1 .r8) (.lit 192))] c4121 c4146 11 w4121.S1 c4121.dirty = true ∧
    edgeOk2 [(60, rg w4121.S2 .rax), (61, rg w4121.S2 .rbx), (62, rg w4121.S2 .rcx), (63, rg w4121.S2 .rdx), (65, rg w4121.S2 .rdi), (66, rg w4121.S2 .rbp), (67, rg w4121.S2 .r8), (68, rg w4121.S2 .r9), (72, rg w4121.S2 .r13), (74, rg w4121.S2 .r15), (100, lane w4121.S2 .mm0 0), (101, lane w4121.S2 .mm0 1), (102, lane w4121.S2 .mm0 2), (103, lane w4121.S2 .mm0 3), (104, lane w4121.S2 .mm1 0), (105, lane w4121.S2 .mm1 1), (106, lane w4121.S2 .mm1 2), (107, lane w4121.S2 .mm1 3), (92, rg w4121.S2 .rdi)] c4121 c4175 11 w4121.S2 c4121.dirty = true := by
  decide +kernel

/-- **`c4146`'s leaves**. -/
theorem w4146_ok :
    edgeOk2 [(60, rg w4146.S0 .rax), (61, rg w4146.S0 .rbx), (62, rg w4146.S0 .rcx), (63, rg w4146.S0 .rdx), (64, rg w4146.S0 .rsi), (65, rg w4146.S0 .rdi), (66, rg w4146.S0 .rbp), (67, rg w4146.S0 .r8), (68, rg w4146.S0 .r9), (72, rg w4146.S0 .r13), (74, rg w4146.S0 .r15), (100, lane w4146.S0 .mm0 0), (101, lane w4146.S0 .mm0 1), (102, lane w4146.S0 .mm0 2), (103, lane w4146.S0 .mm0 3), (104, lane w4146.S0 .mm1 0), (105, lane w4146.S0 .mm1 1), (106, lane w4146.S0 .mm1 2), (107, lane w4146.S0 .mm1 3), (92, .bin .sub .W64 (rg w4146.S0 .r8) (.lit 192))] c4146 c4146 11 w4146.S0 c4146.dirty = true ∧
    edgeOk2 [(61, rg w4146.S1 .rbx), (66, rg w4146.S1 .rbp), (71, rg w4146.S1 .r12), (72, rg w4146.S1 .r13), (74, rg w4146.S1 .r15), (92, .bin .sub .W64 (rg w4146.S1 .rbx) (.lit 8))] c4146 c4211 11 w4146.S1 c4146.dirty = true ∧
    edgeOk2 [(60, rg w4146.S2 .rax), (62, rg w4146.S2 .rcx), (63, rg w4146.S2 .rdx), (64, rg w4146.S2 .rsi), (66, rg w4146.S2 .rbp), (72, rg w4146.S2 .r13), (74, rg w4146.S2 .r15), (100, lane w4146.S2 .mm0 0), (101, lane w4146.S2 .mm0 1), (102, lane w4146.S2 .mm0 2), (103, lane w4146.S2 .mm0 3), (92, rg w4146.S2 .rax)] c4146 c4191 11 w4146.S2 c4146.dirty = true ∧
    edgeOk2 [(60, rg w4146.S3 .rax), (61, rg w4146.S3 .rbx), (62, rg w4146.S3 .rcx), (63, rg w4146.S3 .rdx), (65, rg w4146.S3 .rdi), (66, rg w4146.S3 .rbp), (67, rg w4146.S3 .r8), (68, rg w4146.S3 .r9), (72, rg w4146.S3 .r13), (74, rg w4146.S3 .r15), (100, lane w4146.S3 .mm0 0), (101, lane w4146.S3 .mm0 1), (102, lane w4146.S3 .mm0 2), (103, lane w4146.S3 .mm0 3), (104, lane w4146.S3 .mm1 0), (105, lane w4146.S3 .mm1 1), (106, lane w4146.S3 .mm1 2), (107, lane w4146.S3 .mm1 3), (92, rg w4146.S3 .rdi)] c4146 c4175 11 w4146.S3 c4146.dirty = true := by
  decide +kernel

/-- **`c4175`'s leaves**. -/
theorem w4175_ok :
    edgeOk2 [(60, rg w4175.S0 .rax), (61, rg w4175.S0 .rbx), (62, rg w4175.S0 .rcx), (63, rg w4175.S0 .rdx), (65, rg w4175.S0 .rdi), (66, rg w4175.S0 .rbp), (67, rg w4175.S0 .r8), (68, rg w4175.S0 .r9), (72, rg w4175.S0 .r13), (74, rg w4175.S0 .r15), (100, lane w4175.S0 .mm0 0), (101, lane w4175.S0 .mm0 1), (102, lane w4175.S0 .mm0 2), (103, lane w4175.S0 .mm0 3), (104, lane w4175.S0 .mm1 0), (105, lane w4175.S0 .mm1 1), (106, lane w4175.S0 .mm1 2), (107, lane w4175.S0 .mm1 3), (92, rg w4175.S0 .rdi)] c4175 c4175 11 w4175.S0 c4175.dirty = true ∧
    edgeOk2 [(61, rg w4175.S1 .rbx), (66, rg w4175.S1 .rbp), (71, rg w4175.S1 .r12), (72, rg w4175.S1 .r13), (74, rg w4175.S1 .r15), (92, .bin .sub .W64 (rg w4175.S1 .rbx) (.lit 8))] c4175 c4211 11 w4175.S1 c4175.dirty = true ∧
    edgeOk2 [(60, rg w4175.S2 .rax), (62, rg w4175.S2 .rcx), (63, rg w4175.S2 .rdx), (64, rg w4175.S2 .rsi), (66, rg w4175.S2 .rbp), (72, rg w4175.S2 .r13), (74, rg w4175.S2 .r15), (100, lane w4175.S2 .mm0 0), (101, lane w4175.S2 .mm0 1), (102, lane w4175.S2 .mm0 2), (103, lane w4175.S2 .mm0 3), (92, rg w4175.S2 .rax)] c4175 c4191 11 w4175.S2 c4175.dirty = true := by
  decide +kernel

/-- **`c4191`'s leaves**. -/
theorem w4191_ok :
    edgeOk2 [(60, rg w4191.S0 .rax), (62, rg w4191.S0 .rcx), (63, rg w4191.S0 .rdx), (64, rg w4191.S0 .rsi), (66, rg w4191.S0 .rbp), (72, rg w4191.S0 .r13), (74, rg w4191.S0 .r15), (100, lane w4191.S0 .mm0 0), (101, lane w4191.S0 .mm0 1), (102, lane w4191.S0 .mm0 2), (103, lane w4191.S0 .mm0 3), (92, rg w4191.S0 .rax)] c4191 c4191 11 w4191.S0 c4191.dirty = true ∧
    edgeOk2 [(61, rg w4191.S1 .rbx), (66, rg w4191.S1 .rbp), (71, rg w4191.S1 .r12), (72, rg w4191.S1 .r13), (74, rg w4191.S1 .r15), (92, .bin .sub .W64 (rg w4191.S1 .rbx) (.lit 8))] c4191 c4211 11 w4191.S1 c4191.dirty = true := by
  decide +kernel

/-- **`c4207`'s leaves**. -/
theorem w4207_ok :
    edgeOk2 [(66, rg w4207.S0 .rbp), (71, rg w4207.S0 .r12), (72, rg w4207.S0 .r13)] c4207 c4093 11 w4207.S0 c4207.dirty = true ∧
    edgeOk2 [(61, rg w4207.S0 .rbx), (66, rg w4207.S0 .rbp), (71, rg w4207.S0 .r12), (72, rg w4207.S0 .r13), (74, rg w4207.S0 .r15), (92, .bin .sub .W64 (rg w4207.S0 .rbx) (.lit 8))] c4207 c4211 11 w4207.S0 c4207.dirty = true := by
  decide +kernel

/-- **`c4211`'s leaves**. -/
theorem w4211_ok :
    edgeOk2 [(61, rg w4211.S0 .rbx), (66, rg w4211.S0 .rbp), (71, rg w4211.S0 .r12), (72, rg w4211.S0 .r13), (74, rg w4211.S0 .r15)] c4211 c4207 11 w4211.S0 c4211.dirty = true ∧
    callOk2 [(61, rg w4211.S1 .rbx), (66, rg w4211.S1 .rbp), (71, rg w4211.S1 .r12), (72, rg w4211.S1 .r13), (74, rg w4211.S1 .r15)] [] [] c4211 c4217 11 w4211.S1 c4211.dirty [] [] = true := by
  decide +kernel

/-- **`c4217`'s leaves**. -/
theorem w4217_ok :
    edgeOk2 [(61, rg w4217.S0 .rbx), (66, rg w4217.S0 .rbp), (71, rg w4217.S0 .r12), (72, rg w4217.S0 .r13), (74, rg w4217.S0 .r15)] c4217 c4207 11 w4217.S0 c4217.dirty = true := by
  decide +kernel

/-- **`c4221`'s leaves**. -/
theorem w4221_ok :
    edgeOk2 [(65, rg w4221.S0 .rdi), (66, rg w4221.S0 .rbp), (71, rg w4221.S0 .r12), (73, rg w4221.S0 .r14)] c4221 c4223 11 w4221.S0 c4221.dirty = true := by
  decide +kernel

/-- **`c4223`'s leaves**. -/
theorem w4223_ok :
    callOk2 [(66, rg w4223.S0 .rbp), (71, rg w4223.S0 .r12), (73, rg w4223.S0 .r14)] [] [] c4223 c4230 11 w4223.S0 c4223.dirty [] [] = true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G4
