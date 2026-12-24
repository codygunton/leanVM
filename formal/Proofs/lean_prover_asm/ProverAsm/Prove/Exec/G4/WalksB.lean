module

public import ProverAsm.Prove.Exec.G4.Cuts
public meta import ProverAsm.Prove.Exec.G4.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# G4's walks, part B: `drop_glue::<[Table]>`, the owners' concatenation and the three owners' `Vec`s (4230 to 4565)

One walk from each cut of `ProverAsm.Prove.Exec.G4.Cuts` in the part, and each leaf's edge check, in this module
(the kernel does not unfold another module's walk states).
-/

namespace ProverAsm.Prove.Exec.G4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

sym_walk w4230 := run code jt cuts c4230.i c4230.S
sym_walk w4234 := run code jt cuts c4234.i c4234.S
sym_walk w4271 := run code jt cuts c4271.i c4271.S
sym_walk w4281 := run code jt cuts c4281.i c4281.S
sym_walk w4291 := run code jt cuts c4291.i c4291.S
sym_walk w4299 := run code jt cuts c4299.i c4299.S
sym_walk w4309 := run code jt cuts c4309.i c4309.S
sym_walk w4317 := run code jt cuts c4317.i c4317.S
sym_walk w4325 := run code jt cuts c4325.i c4325.S
sym_walk w4333 := run code jt cuts c4333.i c4333.S
sym_walk w4341 := run code jt cuts c4341.i c4341.S
sym_walk w4346 := run code jt cuts c4346.i c4346.S
sym_walk w4352 := run code jt cuts c4352.i c4352.S
sym_walk w4371 := run code jt cuts c4371.i c4371.S
sym_walk w4389 := run code jt cuts c4389.i c4389.S
sym_walk w4391 := run code jt cuts c4391.i c4391.S
sym_walk w4401 := run code jt cuts c4401.i c4401.S
sym_walk w4419 := run code jt cuts c4419.i c4419.S
sym_walk w4439 := run code jt cuts c4439.i c4439.S
sym_walk w4454 := run code jt cuts c4454.i c4454.S
sym_walk w4456 := run code jt cuts c4456.i c4456.S
sym_walk w4465 := run code jt cuts c4465.i c4465.S
sym_walk w4485 := run code jt cuts c4485.i c4485.S
sym_walk w4503 := run code jt cuts c4503.i c4503.S
sym_walk w4523 := run code jt cuts c4523.i c4523.S
sym_walk w4525 := run code jt cuts c4525.i c4525.S
sym_walk w4534 := run code jt cuts c4534.i c4534.S
sym_walk w4549 := run code jt cuts c4549.i c4549.S
sym_walk w7383 := run code jt cuts c7383.i c7383.S
sym_walk w7395 := run code jt cuts c7395.i c7395.S
sym_walk w7406 := run code jt cuts c7406.i c7406.S

/-! ## The owners' slot lookups, by the slot's value

At `.Lanon.…222`'s load (4411, 4475, 4544: `movq -16(%r8,%rsi,8), %rsi`) the slot `s` (RSI) is the entry's word,
between `2` and `7` by the branches before it; the executor reads a label region only at a known offset, so the
walk from the loop's head stops there and goes on once for each slot (`split k`). -/

/-- The stuck state `S` with RSI the slot `k`. -/
def split (S : SState) (k : Nat) : SState := S.setReg .rsi (some (.lit k))

sym_walk w4411_2 := run code jt cuts 4411 (split w4401.S3 2)
sym_walk w4411_3 := run code jt cuts 4411 (split w4401.S3 3)
sym_walk w4411_4 := run code jt cuts 4411 (split w4401.S3 4)
sym_walk w4411_5 := run code jt cuts 4411 (split w4401.S3 5)
sym_walk w4411_6 := run code jt cuts 4411 (split w4401.S3 6)
sym_walk w4411_7 := run code jt cuts 4411 (split w4401.S3 7)
sym_walk w4475_2 := run code jt cuts 4475 (split w4465.S3 2)
sym_walk w4475_3 := run code jt cuts 4475 (split w4465.S3 3)
sym_walk w4475_4 := run code jt cuts 4475 (split w4465.S3 4)
sym_walk w4475_5 := run code jt cuts 4475 (split w4465.S3 5)
sym_walk w4475_6 := run code jt cuts 4475 (split w4465.S3 6)
sym_walk w4475_7 := run code jt cuts 4475 (split w4465.S3 7)
sym_walk w4544_2 := run code jt cuts 4544 (split w4534.S3 2)
sym_walk w4544_3 := run code jt cuts 4544 (split w4534.S3 3)
sym_walk w4544_4 := run code jt cuts 4544 (split w4534.S3 4)
sym_walk w4544_5 := run code jt cuts 4544 (split w4534.S3 5)
sym_walk w4544_6 := run code jt cuts 4544 (split w4534.S3 6)
sym_walk w4544_7 := run code jt cuts 4544 (split w4534.S3 7)

/-! ## The edge checks -/

/-- **`c4230`'s leaves**. -/
theorem w4230_ok :
    edgeOk2 [(66, rg w4230.S0 .rbp), (73, rg w4230.S0 .r14)] c4230 c4234 11 w4230.S0 c4230.dirty = true ∧
    callOk2 [(66, rg w4230.S1 .rbp), (73, rg w4230.S1 .r14)] [] [] c4230 c4234 11 w4230.S1 c4230.dirty [] [] = true := by
  decide +kernel

/-- **`c4234`'s leaves**; not here: a panic or failed allocation (back at 4262). -/
theorem w4234_ok :
    edgeOk2 [(61, rg w4234.S0 .rbx), (66, rg w4234.S0 .rbp), (72, rg w4234.S0 .r13), (74, rg w4234.S0 .r15)] c4234 c4281 11 w4234.S0 c4234.dirty = true ∧
    callOk2 [(61, rg w4234.S1 .rbx), (66, rg w4234.S1 .rbp), (71, rg w4234.S1 .r12), (74, rg w4234.S1 .r15)] [(.rax, 60)] [] c4234 c4271 11 w4234.S1 c4234.dirty [] [] = true := by
  decide +kernel

/-- **`c4271`'s leaves**; not here: a panic or failed allocation (back at 4262). -/
theorem w4271_ok :
    edgeOk2 [(61, rg w4271.S0 .rbx), (66, rg w4271.S0 .rbp), (72, rg w4271.S0 .r13), (74, rg w4271.S0 .r15)] c4271 c4281 11 w4271.S0 c4271.dirty = true := by
  decide +kernel

/-- **`c4281`'s leaves**. -/
theorem w4281_ok :
    callOk2 [(61, rg w4281.S0 .rbx), (66, rg w4281.S0 .rbp)] [] [] c4281 c7383 11 w4281.S0 c4281.dirty [(0, 488, 504)] [] = true ∧
    edgeOk2 [(61, rg w4281.S1 .rbx), (71, rg w4281.S1 .r12), (72, rg w4281.S1 .r13), (73, rg w4281.S1 .r14), (74, rg w4281.S1 .r15)] c4281 c4299 11 w4281.S1 c4281.dirty = true ∧
    edgeOk2 [(61, rg w4281.S1 .rbx), (71, rg w4281.S1 .r12), (72, rg w4281.S1 .r13), (73, rg w4281.S1 .r14), (74, rg w4281.S1 .r15)] c4281 c4291 11 w4281.S1 c4281.dirty = true := by
  decide +kernel

/-- **`c4291`'s leaves**. -/
theorem w4291_ok :
    callOk2 [(61, rg w4291.S0 .rbx), (71, rg w4291.S0 .r12), (72, rg w4291.S0 .r13), (73, rg w4291.S0 .r14), (74, rg w4291.S0 .r15)] [] [] c4291 c4299 11 w4291.S0 c4291.dirty [] [] = true := by
  decide +kernel

/-- **`c4299`'s leaves**. -/
theorem w4299_ok :
    callOk2 [(61, rg w4299.S0 .rbx), (66, rg w4299.S0 .rbp)] [] [] c4299 c7395 11 w4299.S0 c4299.dirty [(0, 488, 504)] [] = true ∧
    edgeOk2 [(61, rg w4299.S1 .rbx), (71, rg w4299.S1 .r12), (72, rg w4299.S1 .r13), (73, rg w4299.S1 .r14), (74, rg w4299.S1 .r15)] c4299 c4317 11 w4299.S1 c4299.dirty = true ∧
    edgeOk2 [(61, rg w4299.S1 .rbx), (71, rg w4299.S1 .r12), (72, rg w4299.S1 .r13), (73, rg w4299.S1 .r14), (74, rg w4299.S1 .r15)] c4299 c4309 11 w4299.S1 c4299.dirty = true := by
  decide +kernel

/-- **`c4309`'s leaves**. -/
theorem w4309_ok :
    callOk2 [(61, rg w4309.S0 .rbx), (71, rg w4309.S0 .r12), (72, rg w4309.S0 .r13), (73, rg w4309.S0 .r14), (74, rg w4309.S0 .r15)] [] [] c4309 c4317 11 w4309.S0 c4309.dirty [] [] = true := by
  decide +kernel

/-- **`c4317`'s leaves**. -/
theorem w4317_ok :
    callOk2 [(61, rg w4317.S0 .rbx)] [] [] c4317 c7406 11 w4317.S0 c4317.dirty [(0, 488, 504)] [] = true ∧
    edgeOk2 [(61, rg w4317.S1 .rbx), (71, rg w4317.S1 .r12)] c4317 c4333 11 w4317.S1 c4317.dirty = true ∧
    edgeOk2 [(61, rg w4317.S1 .rbx), (71, rg w4317.S1 .r12), (72, rg w4317.S1 .r13)] c4317 c4325 11 w4317.S1 c4317.dirty = true := by
  decide +kernel

/-- **`c4325`'s leaves**. -/
theorem w4325_ok :
    callOk2 [(61, rg w4325.S0 .rbx), (71, rg w4325.S0 .r12)] [] [] c4325 c4333 11 w4325.S0 c4325.dirty [] [] = true := by
  decide +kernel

/-- **`c4333`'s leaves**. -/
theorem w4333_ok :
    edgeOk2 [(61, rg w4333.S0 .rbx), (71, rg w4333.S0 .r12), (73, rg w4333.S0 .r14)] c4333 c4341 11 w4333.S0 c4333.dirty = true ∧
    callOk2 [(61, rg w4333.S1 .rbx), (71, rg w4333.S1 .r12), (73, rg w4333.S1 .r14)] [] [] c4333 c4341 11 w4333.S1 c4333.dirty [] [] = true := by
  decide +kernel

/-- **`c4341`'s leaves**. -/
theorem w4341_ok :
    edgeOk2 [(61, rg w4341.S0 .rbx), (71, rg w4341.S0 .r12), (73, rg w4341.S0 .r14)] c4341 c4346 11 w4341.S0 c4341.dirty = true ∧
    callOk2 [(61, rg w4341.S1 .rbx), (71, rg w4341.S1 .r12), (73, rg w4341.S1 .r14)] [] [] c4341 c4346 11 w4341.S1 c4341.dirty [] [] = true := by
  decide +kernel

/-- **`c4346`'s leaves**. -/
theorem w4346_ok :
    edgeOk2 [(71, rg w4346.S0 .r12), (73, rg w4346.S0 .r14)] c4346 c4352 11 w4346.S0 c4346.dirty = true ∧
    callOk2 [(71, rg w4346.S1 .r12), (73, rg w4346.S1 .r14)] [] [] c4346 c4352 11 w4346.S1 c4346.dirty [] [] = true := by
  decide +kernel

/-- **`c4352`'s leaves**. -/
theorem w4352_ok :
    edgeOk2 [(60, rg w4352.S0 .rax), (71, rg w4352.S0 .r12), (72, rg w4352.S0 .r13), (73, rg w4352.S0 .r14), (74, rg w4352.S0 .r15)] c4352 c4419 11 w4352.S0 c4352.dirty = true ∧
    edgeOk2 [(60, rg w4352.S1 .rax), (62, rg w4352.S1 .rcx), (63, rg w4352.S1 .rdx), (66, rg w4352.S1 .rbp), (68, rg w4352.S1 .r9), (71, rg w4352.S1 .r12), (72, rg w4352.S1 .r13), (73, rg w4352.S1 .r14), (74, rg w4352.S1 .r15), (92, rg w4352.S1 .r14)] c4352 c4401 11 w4352.S1 c4352.dirty = true ∧
    callOk2 [(61, rg w4352.S2 .rbx), (66, rg w4352.S2 .rbp), (71, rg w4352.S2 .r12), (72, rg w4352.S2 .r13), (73, rg w4352.S2 .r14), (74, rg w4352.S2 .r15)] [(.rax, 60)] [] c4352 c4371 11 w4352.S2 c4352.dirty [] [] = true := by
  decide +kernel

/-- **`c4371`'s leaves**; not here: a panic or failed allocation (back at 4510). -/
theorem w4371_ok :
    edgeOk2 [(60, rg w4371.S0 .rax), (62, rg w4371.S0 .rcx), (63, rg w4371.S0 .rdx), (66, rg w4371.S0 .rbp), (68, rg w4371.S0 .r9), (71, rg w4371.S0 .r12), (72, rg w4371.S0 .r13), (73, rg w4371.S0 .r14), (74, rg w4371.S0 .r15), (92, rg w4371.S0 .r14)] c4371 c4401 11 w4371.S0 c4371.dirty = true := by
  decide +kernel

/-- **`c4389`'s leaves**. -/
theorem w4389_ok :
    edgeOk2 [(60, rg w4389.S0 .rax), (62, rg w4389.S0 .rcx), (63, rg w4389.S0 .rdx), (64, rg w4389.S0 .rsi), (66, rg w4389.S0 .rbp), (67, rg w4389.S0 .r8), (68, rg w4389.S0 .r9), (71, rg w4389.S0 .r12), (72, rg w4389.S0 .r13), (73, rg w4389.S0 .r14), (74, rg w4389.S0 .r15), (92, .bin .sub .W64 (rg w4389.S0 .rcx) (.lit 16))] c4389 c4391 11 w4389.S0 c4389.dirty = true := by
  decide +kernel

/-- **`c4391`'s leaves**. -/
theorem w4391_ok :
    edgeOk2 [(60, rg w4391.S0 .rax), (71, rg w4391.S0 .r12), (72, rg w4391.S0 .r13), (73, rg w4391.S0 .r14), (74, rg w4391.S0 .r15)] c4391 c4419 11 w4391.S0 c4391.dirty = true ∧
    edgeOk2 [(60, rg w4391.S1 .rax), (62, rg w4391.S1 .rcx), (63, rg w4391.S1 .rdx), (66, rg w4391.S1 .rbp), (68, rg w4391.S1 .r9), (71, rg w4391.S1 .r12), (72, rg w4391.S1 .r13), (73, rg w4391.S1 .r14), (74, rg w4391.S1 .r15), (92, rg w4391.S1 .r14)] c4391 c4401 11 w4391.S1 c4391.dirty = true := by
  decide +kernel

/-- **`c4401`'s leaves**; not here: a panic or failed allocation (back at 7621), the slot lookup at 4411 (`split`). -/
theorem w4401_ok :
    edgeOk2 [(60, rg w4401.S0 .rax), (71, rg w4401.S0 .r12), (72, rg w4401.S0 .r13), (73, rg w4401.S0 .r14), (74, rg w4401.S0 .r15)] c4401 c4419 11 w4401.S0 c4401.dirty = true ∧
    edgeOk2 [(60, rg w4401.S1 .rax), (62, rg w4401.S1 .rcx), (63, rg w4401.S1 .rdx), (64, rg w4401.S1 .rsi), (66, rg w4401.S1 .rbp), (68, rg w4401.S1 .r9), (71, rg w4401.S1 .r12), (72, rg w4401.S1 .r13), (73, rg w4401.S1 .r14), (74, rg w4401.S1 .r15), (92, .bin .sub .W64 (rg w4401.S1 .rcx) (.lit 16))] c4401 c4389 11 w4401.S1 c4401.dirty = true := by
  decide +kernel

/-- **`c4419`'s leaves**. -/
theorem w4419_ok :
    edgeOk2 [(62, rg w4419.S0 .rcx), (69, rg w4419.S0 .r10), (71, rg w4419.S0 .r12), (72, rg w4419.S0 .r13), (73, rg w4419.S0 .r14), (74, rg w4419.S0 .r15)] c4419 c4485 11 w4419.S0 c4419.dirty = true ∧
    edgeOk2 [(60, rg w4419.S1 .rax), (62, rg w4419.S1 .rcx), (63, rg w4419.S1 .rdx), (66, rg w4419.S1 .rbp), (71, rg w4419.S1 .r12), (72, rg w4419.S1 .r13), (73, rg w4419.S1 .r14), (74, rg w4419.S1 .r15), (92, rg w4419.S1 .r14)] c4419 c4465 11 w4419.S1 c4419.dirty = true ∧
    callOk2 [(61, rg w4419.S2 .rbx), (66, rg w4419.S2 .rbp), (71, rg w4419.S2 .r12), (72, rg w4419.S2 .r13), (73, rg w4419.S2 .r14), (74, rg w4419.S2 .r15)] [(.rax, 60)] [] c4419 c4439 11 w4419.S2 c4419.dirty [] [] = true := by
  decide +kernel

/-- **`c4439`'s leaves**; not here: a panic or failed allocation (back at 4510). -/
theorem w4439_ok :
    edgeOk2 [(60, rg w4439.S0 .rax), (62, rg w4439.S0 .rcx), (63, rg w4439.S0 .rdx), (66, rg w4439.S0 .rbp), (71, rg w4439.S0 .r12), (72, rg w4439.S0 .r13), (73, rg w4439.S0 .r14), (74, rg w4439.S0 .r15), (92, rg w4439.S0 .r14)] c4439 c4465 11 w4439.S0 c4439.dirty = true := by
  decide +kernel

/-- **`c4454`'s leaves**. -/
theorem w4454_ok :
    edgeOk2 [(60, rg w4454.S0 .rax), (62, rg w4454.S0 .rcx), (63, rg w4454.S0 .rdx), (64, rg w4454.S0 .rsi), (66, rg w4454.S0 .rbp), (67, rg w4454.S0 .r8), (71, rg w4454.S0 .r12), (72, rg w4454.S0 .r13), (73, rg w4454.S0 .r14), (74, rg w4454.S0 .r15), (92, .bin .sub .W64 (rg w4454.S0 .rdx) (.lit 16))] c4454 c4456 11 w4454.S0 c4454.dirty = true := by
  decide +kernel

/-- **`c4456`'s leaves**. -/
theorem w4456_ok :
    edgeOk2 [(62, rg w4456.S0 .rcx), (69, rg w4456.S0 .r10), (71, rg w4456.S0 .r12), (72, rg w4456.S0 .r13), (73, rg w4456.S0 .r14), (74, rg w4456.S0 .r15)] c4456 c4485 11 w4456.S0 c4456.dirty = true ∧
    edgeOk2 [(60, rg w4456.S1 .rax), (62, rg w4456.S1 .rcx), (63, rg w4456.S1 .rdx), (66, rg w4456.S1 .rbp), (71, rg w4456.S1 .r12), (72, rg w4456.S1 .r13), (73, rg w4456.S1 .r14), (74, rg w4456.S1 .r15), (92, rg w4456.S1 .r14)] c4456 c4465 11 w4456.S1 c4456.dirty = true := by
  decide +kernel

/-- **`c4465`'s leaves**; not here: a panic or failed allocation (back at 7621), the slot lookup at 4475 (`split`). -/
theorem w4465_ok :
    edgeOk2 [(62, rg w4465.S0 .rcx), (69, rg w4465.S0 .r10), (71, rg w4465.S0 .r12), (72, rg w4465.S0 .r13), (73, rg w4465.S0 .r14), (74, rg w4465.S0 .r15)] c4465 c4485 11 w4465.S0 c4465.dirty = true ∧
    edgeOk2 [(60, rg w4465.S1 .rax), (62, rg w4465.S1 .rcx), (63, rg w4465.S1 .rdx), (64, rg w4465.S1 .rsi), (66, rg w4465.S1 .rbp), (71, rg w4465.S1 .r12), (72, rg w4465.S1 .r13), (73, rg w4465.S1 .r14), (74, rg w4465.S1 .r15), (92, .bin .sub .W64 (rg w4465.S1 .rdx) (.lit 16))] c4465 c4454 11 w4465.S1 c4465.dirty = true := by
  decide +kernel

/-- **`c4485`'s leaves**. -/
theorem w4485_ok :
    edgeOk2 [(60, rg w4485.S0 .rax), (62, rg w4485.S0 .rcx), (74, rg w4485.S0 .r15)] c4485 c4549 11 w4485.S0 c4485.dirty = true ∧
    edgeOk2 [(60, rg w4485.S1 .rax), (62, rg w4485.S1 .rcx), (63, rg w4485.S1 .rdx), (71, rg w4485.S1 .r12), (72, rg w4485.S1 .r13), (73, rg w4485.S1 .r14), (74, rg w4485.S1 .r15), (92, rg w4485.S1 .r14)] c4485 c4534 11 w4485.S1 c4485.dirty = true ∧
    callOk2 [(61, rg w4485.S2 .rbx), (71, rg w4485.S2 .r12), (72, rg w4485.S2 .r13), (73, rg w4485.S2 .r14), (74, rg w4485.S2 .r15)] [(.rax, 60)] [] c4485 c4503 11 w4485.S2 c4485.dirty [] [] = true := by
  decide +kernel

/-- **`c4503`'s leaves**; not here: a panic or failed allocation (back at 4510). -/
theorem w4503_ok :
    edgeOk2 [(60, rg w4503.S0 .rax), (62, rg w4503.S0 .rcx), (63, rg w4503.S0 .rdx), (71, rg w4503.S0 .r12), (72, rg w4503.S0 .r13), (73, rg w4503.S0 .r14), (74, rg w4503.S0 .r15), (92, rg w4503.S0 .r14)] c4503 c4534 11 w4503.S0 c4503.dirty = true := by
  decide +kernel

/-- **`c4523`'s leaves**. -/
theorem w4523_ok :
    edgeOk2 [(60, rg w4523.S0 .rax), (62, rg w4523.S0 .rcx), (63, rg w4523.S0 .rdx), (64, rg w4523.S0 .rsi), (67, rg w4523.S0 .r8), (71, rg w4523.S0 .r12), (72, rg w4523.S0 .r13), (73, rg w4523.S0 .r14), (74, rg w4523.S0 .r15), (92, .bin .sub .W64 (rg w4523.S0 .rdx) (.lit 16))] c4523 c4525 11 w4523.S0 c4523.dirty = true := by
  decide +kernel

/-- **`c4525`'s leaves**. -/
theorem w4525_ok :
    edgeOk2 [(60, rg w4525.S0 .rax), (62, rg w4525.S0 .rcx), (74, rg w4525.S0 .r15)] c4525 c4549 11 w4525.S0 c4525.dirty = true ∧
    edgeOk2 [(60, rg w4525.S1 .rax), (62, rg w4525.S1 .rcx), (63, rg w4525.S1 .rdx), (71, rg w4525.S1 .r12), (72, rg w4525.S1 .r13), (73, rg w4525.S1 .r14), (74, rg w4525.S1 .r15), (92, rg w4525.S1 .r14)] c4525 c4534 11 w4525.S1 c4525.dirty = true := by
  decide +kernel

/-- **`c4534`'s leaves**; not here: a panic or failed allocation (back at 7621), the slot lookup at 4544 (`split`). -/
theorem w4534_ok :
    edgeOk2 [(60, rg w4534.S0 .rax), (62, rg w4534.S0 .rcx), (74, rg w4534.S0 .r15)] c4534 c4549 11 w4534.S0 c4534.dirty = true ∧
    edgeOk2 [(60, rg w4534.S1 .rax), (62, rg w4534.S1 .rcx), (63, rg w4534.S1 .rdx), (64, rg w4534.S1 .rsi), (71, rg w4534.S1 .r12), (72, rg w4534.S1 .r13), (73, rg w4534.S1 .r14), (74, rg w4534.S1 .r15), (92, .bin .sub .W64 (rg w4534.S1 .rdx) (.lit 16))] c4534 c4523 11 w4534.S1 c4534.dirty = true := by
  decide +kernel

/-- **`c4549`'s leaves**. -/
theorem w4549_ok :
    edgeOk2 [] c4549 c4566 11 w4549.S0 c4549.dirty = true ∧
    callOk2 [] [] [] c4549 c4566 11 w4549.S1 c4549.dirty [] [] = true := by
  decide +kernel

/-- **`c7383`'s leaves**. -/
theorem w7383_ok :
    edgeOk2 [(61, rg w7383.S0 .rbx), (71, rg w7383.S0 .r12), (72, rg w7383.S0 .r13), (73, rg w7383.S0 .r14), (74, rg w7383.S0 .r15)] c7383 c4291 11 w7383.S0 c7383.dirty = true := by
  decide +kernel

/-- **`c7395`'s leaves**. -/
theorem w7395_ok :
    edgeOk2 [(61, rg w7395.S0 .rbx), (71, rg w7395.S0 .r12), (72, rg w7395.S0 .r13), (73, rg w7395.S0 .r14), (74, rg w7395.S0 .r15)] c7395 c4309 11 w7395.S0 c7395.dirty = true := by
  decide +kernel

/-- **`c7406`'s leaves**. -/
theorem w7406_ok :
    edgeOk2 [(61, rg w7406.S0 .rbx), (71, rg w7406.S0 .r12), (72, rg w7406.S0 .r13)] c7406 c4325 11 w7406.S0 c7406.dirty = true := by
  decide +kernel

/-- **`c4401` with the slot 2's leaves**. -/
theorem w4411_2_ok :
    edgeOk2 [(60, rg w4411_2.S0 .rax), (62, rg w4411_2.S0 .rcx), (63, rg w4411_2.S0 .rdx), (64, rg w4411_2.S0 .rsi), (66, rg w4411_2.S0 .rbp), (67, rg w4411_2.S0 .r8), (68, rg w4411_2.S0 .r9), (71, rg w4411_2.S0 .r12), (72, rg w4411_2.S0 .r13), (73, rg w4411_2.S0 .r14), (74, rg w4411_2.S0 .r15), (92, .bin .sub .W64 (rg w4411_2.S0 .rcx) (.lit 16))] c4401 c4391 11 w4411_2.S0 c4401.dirty = true := by
  decide +kernel

/-- **`c4401` with the slot 3's leaves**. -/
theorem w4411_3_ok :
    edgeOk2 [(60, rg w4411_3.S0 .rax), (62, rg w4411_3.S0 .rcx), (63, rg w4411_3.S0 .rdx), (64, rg w4411_3.S0 .rsi), (66, rg w4411_3.S0 .rbp), (67, rg w4411_3.S0 .r8), (68, rg w4411_3.S0 .r9), (71, rg w4411_3.S0 .r12), (72, rg w4411_3.S0 .r13), (73, rg w4411_3.S0 .r14), (74, rg w4411_3.S0 .r15), (92, .bin .sub .W64 (rg w4411_3.S0 .rcx) (.lit 16))] c4401 c4391 11 w4411_3.S0 c4401.dirty = true := by
  decide +kernel

/-- **`c4401` with the slot 4's leaves**. -/
theorem w4411_4_ok :
    edgeOk2 [(60, rg w4411_4.S0 .rax), (62, rg w4411_4.S0 .rcx), (63, rg w4411_4.S0 .rdx), (64, rg w4411_4.S0 .rsi), (66, rg w4411_4.S0 .rbp), (67, rg w4411_4.S0 .r8), (68, rg w4411_4.S0 .r9), (71, rg w4411_4.S0 .r12), (72, rg w4411_4.S0 .r13), (73, rg w4411_4.S0 .r14), (74, rg w4411_4.S0 .r15), (92, .bin .sub .W64 (rg w4411_4.S0 .rcx) (.lit 16))] c4401 c4391 11 w4411_4.S0 c4401.dirty = true := by
  decide +kernel

/-- **`c4401` with the slot 5's leaves**. -/
theorem w4411_5_ok :
    edgeOk2 [(60, rg w4411_5.S0 .rax), (62, rg w4411_5.S0 .rcx), (63, rg w4411_5.S0 .rdx), (64, rg w4411_5.S0 .rsi), (66, rg w4411_5.S0 .rbp), (67, rg w4411_5.S0 .r8), (68, rg w4411_5.S0 .r9), (71, rg w4411_5.S0 .r12), (72, rg w4411_5.S0 .r13), (73, rg w4411_5.S0 .r14), (74, rg w4411_5.S0 .r15), (92, .bin .sub .W64 (rg w4411_5.S0 .rcx) (.lit 16))] c4401 c4391 11 w4411_5.S0 c4401.dirty = true := by
  decide +kernel

/-- **`c4401` with the slot 6's leaves**. -/
theorem w4411_6_ok :
    edgeOk2 [(60, rg w4411_6.S0 .rax), (62, rg w4411_6.S0 .rcx), (63, rg w4411_6.S0 .rdx), (64, rg w4411_6.S0 .rsi), (66, rg w4411_6.S0 .rbp), (67, rg w4411_6.S0 .r8), (68, rg w4411_6.S0 .r9), (71, rg w4411_6.S0 .r12), (72, rg w4411_6.S0 .r13), (73, rg w4411_6.S0 .r14), (74, rg w4411_6.S0 .r15), (92, .bin .sub .W64 (rg w4411_6.S0 .rcx) (.lit 16))] c4401 c4391 11 w4411_6.S0 c4401.dirty = true := by
  decide +kernel

/-- **`c4401` with the slot 7's leaves**. -/
theorem w4411_7_ok :
    edgeOk2 [(60, rg w4411_7.S0 .rax), (62, rg w4411_7.S0 .rcx), (63, rg w4411_7.S0 .rdx), (64, rg w4411_7.S0 .rsi), (66, rg w4411_7.S0 .rbp), (67, rg w4411_7.S0 .r8), (68, rg w4411_7.S0 .r9), (71, rg w4411_7.S0 .r12), (72, rg w4411_7.S0 .r13), (73, rg w4411_7.S0 .r14), (74, rg w4411_7.S0 .r15), (92, .bin .sub .W64 (rg w4411_7.S0 .rcx) (.lit 16))] c4401 c4391 11 w4411_7.S0 c4401.dirty = true := by
  decide +kernel

/-- **`c4465` with the slot 2's leaves**. -/
theorem w4475_2_ok :
    edgeOk2 [(60, rg w4475_2.S0 .rax), (62, rg w4475_2.S0 .rcx), (63, rg w4475_2.S0 .rdx), (64, rg w4475_2.S0 .rsi), (66, rg w4475_2.S0 .rbp), (67, rg w4475_2.S0 .r8), (71, rg w4475_2.S0 .r12), (72, rg w4475_2.S0 .r13), (73, rg w4475_2.S0 .r14), (74, rg w4475_2.S0 .r15), (92, .bin .sub .W64 (rg w4475_2.S0 .rdx) (.lit 16))] c4465 c4456 11 w4475_2.S0 c4465.dirty = true := by
  decide +kernel

/-- **`c4465` with the slot 3's leaves**. -/
theorem w4475_3_ok :
    edgeOk2 [(60, rg w4475_3.S0 .rax), (62, rg w4475_3.S0 .rcx), (63, rg w4475_3.S0 .rdx), (64, rg w4475_3.S0 .rsi), (66, rg w4475_3.S0 .rbp), (67, rg w4475_3.S0 .r8), (71, rg w4475_3.S0 .r12), (72, rg w4475_3.S0 .r13), (73, rg w4475_3.S0 .r14), (74, rg w4475_3.S0 .r15), (92, .bin .sub .W64 (rg w4475_3.S0 .rdx) (.lit 16))] c4465 c4456 11 w4475_3.S0 c4465.dirty = true := by
  decide +kernel

/-- **`c4465` with the slot 4's leaves**. -/
theorem w4475_4_ok :
    edgeOk2 [(60, rg w4475_4.S0 .rax), (62, rg w4475_4.S0 .rcx), (63, rg w4475_4.S0 .rdx), (64, rg w4475_4.S0 .rsi), (66, rg w4475_4.S0 .rbp), (67, rg w4475_4.S0 .r8), (71, rg w4475_4.S0 .r12), (72, rg w4475_4.S0 .r13), (73, rg w4475_4.S0 .r14), (74, rg w4475_4.S0 .r15), (92, .bin .sub .W64 (rg w4475_4.S0 .rdx) (.lit 16))] c4465 c4456 11 w4475_4.S0 c4465.dirty = true := by
  decide +kernel

/-- **`c4465` with the slot 5's leaves**. -/
theorem w4475_5_ok :
    edgeOk2 [(60, rg w4475_5.S0 .rax), (62, rg w4475_5.S0 .rcx), (63, rg w4475_5.S0 .rdx), (64, rg w4475_5.S0 .rsi), (66, rg w4475_5.S0 .rbp), (67, rg w4475_5.S0 .r8), (71, rg w4475_5.S0 .r12), (72, rg w4475_5.S0 .r13), (73, rg w4475_5.S0 .r14), (74, rg w4475_5.S0 .r15), (92, .bin .sub .W64 (rg w4475_5.S0 .rdx) (.lit 16))] c4465 c4456 11 w4475_5.S0 c4465.dirty = true := by
  decide +kernel

/-- **`c4465` with the slot 6's leaves**. -/
theorem w4475_6_ok :
    edgeOk2 [(60, rg w4475_6.S0 .rax), (62, rg w4475_6.S0 .rcx), (63, rg w4475_6.S0 .rdx), (64, rg w4475_6.S0 .rsi), (66, rg w4475_6.S0 .rbp), (67, rg w4475_6.S0 .r8), (71, rg w4475_6.S0 .r12), (72, rg w4475_6.S0 .r13), (73, rg w4475_6.S0 .r14), (74, rg w4475_6.S0 .r15), (92, .bin .sub .W64 (rg w4475_6.S0 .rdx) (.lit 16))] c4465 c4456 11 w4475_6.S0 c4465.dirty = true := by
  decide +kernel

/-- **`c4465` with the slot 7's leaves**. -/
theorem w4475_7_ok :
    edgeOk2 [(60, rg w4475_7.S0 .rax), (62, rg w4475_7.S0 .rcx), (63, rg w4475_7.S0 .rdx), (64, rg w4475_7.S0 .rsi), (66, rg w4475_7.S0 .rbp), (67, rg w4475_7.S0 .r8), (71, rg w4475_7.S0 .r12), (72, rg w4475_7.S0 .r13), (73, rg w4475_7.S0 .r14), (74, rg w4475_7.S0 .r15), (92, .bin .sub .W64 (rg w4475_7.S0 .rdx) (.lit 16))] c4465 c4456 11 w4475_7.S0 c4465.dirty = true := by
  decide +kernel

/-- **`c4534` with the slot 2's leaves**. -/
theorem w4544_2_ok :
    edgeOk2 [(60, rg w4544_2.S0 .rax), (62, rg w4544_2.S0 .rcx), (63, rg w4544_2.S0 .rdx), (64, rg w4544_2.S0 .rsi), (67, rg w4544_2.S0 .r8), (71, rg w4544_2.S0 .r12), (72, rg w4544_2.S0 .r13), (73, rg w4544_2.S0 .r14), (74, rg w4544_2.S0 .r15), (92, .bin .sub .W64 (rg w4544_2.S0 .rdx) (.lit 16))] c4534 c4525 11 w4544_2.S0 c4534.dirty = true := by
  decide +kernel

/-- **`c4534` with the slot 3's leaves**. -/
theorem w4544_3_ok :
    edgeOk2 [(60, rg w4544_3.S0 .rax), (62, rg w4544_3.S0 .rcx), (63, rg w4544_3.S0 .rdx), (64, rg w4544_3.S0 .rsi), (67, rg w4544_3.S0 .r8), (71, rg w4544_3.S0 .r12), (72, rg w4544_3.S0 .r13), (73, rg w4544_3.S0 .r14), (74, rg w4544_3.S0 .r15), (92, .bin .sub .W64 (rg w4544_3.S0 .rdx) (.lit 16))] c4534 c4525 11 w4544_3.S0 c4534.dirty = true := by
  decide +kernel

/-- **`c4534` with the slot 4's leaves**. -/
theorem w4544_4_ok :
    edgeOk2 [(60, rg w4544_4.S0 .rax), (62, rg w4544_4.S0 .rcx), (63, rg w4544_4.S0 .rdx), (64, rg w4544_4.S0 .rsi), (67, rg w4544_4.S0 .r8), (71, rg w4544_4.S0 .r12), (72, rg w4544_4.S0 .r13), (73, rg w4544_4.S0 .r14), (74, rg w4544_4.S0 .r15), (92, .bin .sub .W64 (rg w4544_4.S0 .rdx) (.lit 16))] c4534 c4525 11 w4544_4.S0 c4534.dirty = true := by
  decide +kernel

/-- **`c4534` with the slot 5's leaves**. -/
theorem w4544_5_ok :
    edgeOk2 [(60, rg w4544_5.S0 .rax), (62, rg w4544_5.S0 .rcx), (63, rg w4544_5.S0 .rdx), (64, rg w4544_5.S0 .rsi), (67, rg w4544_5.S0 .r8), (71, rg w4544_5.S0 .r12), (72, rg w4544_5.S0 .r13), (73, rg w4544_5.S0 .r14), (74, rg w4544_5.S0 .r15), (92, .bin .sub .W64 (rg w4544_5.S0 .rdx) (.lit 16))] c4534 c4525 11 w4544_5.S0 c4534.dirty = true := by
  decide +kernel

/-- **`c4534` with the slot 6's leaves**. -/
theorem w4544_6_ok :
    edgeOk2 [(60, rg w4544_6.S0 .rax), (62, rg w4544_6.S0 .rcx), (63, rg w4544_6.S0 .rdx), (64, rg w4544_6.S0 .rsi), (67, rg w4544_6.S0 .r8), (71, rg w4544_6.S0 .r12), (72, rg w4544_6.S0 .r13), (73, rg w4544_6.S0 .r14), (74, rg w4544_6.S0 .r15), (92, .bin .sub .W64 (rg w4544_6.S0 .rdx) (.lit 16))] c4534 c4525 11 w4544_6.S0 c4534.dirty = true := by
  decide +kernel

/-- **`c4534` with the slot 7's leaves**. -/
theorem w4544_7_ok :
    edgeOk2 [(60, rg w4544_7.S0 .rax), (62, rg w4544_7.S0 .rcx), (63, rg w4544_7.S0 .rdx), (64, rg w4544_7.S0 .rsi), (67, rg w4544_7.S0 .r8), (71, rg w4544_7.S0 .r12), (72, rg w4544_7.S0 .r13), (73, rg w4544_7.S0 .r14), (74, rg w4544_7.S0 .r15), (92, .bin .sub .W64 (rg w4544_7.S0 .rdx) (.lit 16))] c4534 c4525 11 w4544_7.S0 c4534.dirty = true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G4
