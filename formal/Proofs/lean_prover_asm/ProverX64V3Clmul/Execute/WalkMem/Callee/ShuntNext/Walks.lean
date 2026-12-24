module

public import ProverX64V3Clmul.Execute.WalkNext
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
public meta import Elf.X64.Sym.WalkCmd

/-!
# `GenericShunt<Map<Range<u32>, walk::<Mem>::{closure#22}>, …>::next` (x86-64): the walks

`wEnt`, from the entry: the range done (`ret`, EAX `0`), the cell in range (`ret`, EAX `1`), or
past `MAX_CELLS`, the call of `ExecError::new` (into `8(%rsp)`, the fault at `112(%rsp)`).
`wRet`, from the call's return: the error's first word `-1` (`ret`, EAX `1`), the residual not
`Ok` (cut at 46: its drop), or the error copied to the residual (`ret`, EAX `0`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.ShuntNext

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteWalkNext

@[expose] public section

/-- The function's stack: four pushes, 184 bytes of locals and the call's return slot. -/
def shuntFrame : Nat := 224

/-- The entry: region 0 the frame and the return address, 1 the iterator, 2 `base`, 3 the
program's pointer and the pc; 2 and 3 read-only. -/
def entS : SState :=
  initRo [2, 3] [232, 32, 4, 12] [(.rsp, .ptr 0 224), (.rdi, .ptr 1 0)] [] []
    [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0)]

/-- `start + 1`, as the walk stores it. -/
def startNext : Sym := .un .trunc .W32 (.bin .add .W64 (.load 1 16 4) (.lit 1))

/-- The cell, `start + base`. -/
def cellS : Sym := .bin .add .W64 (.load 1 16 4) (.load 2 0 4)

/-- At the call's return: region 0 the frame, 1 the residual (RBX). -/
def retS : SState := init [232, 104] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

end

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) [] 0 entS
sym_walk wRet := run code (jumpTable code) [46] 38 retS

public section

/-! ## The leaves -/

theorem entry_zero : entryOffset = 0 := by decide +kernel

/-- The range done: nothing written, EAX `0`. -/
theorem none_leaf : wEnt.S0.mem = [] ∧ wEnt.S0.reg .rsp = some (.ptr 0 ((shuntFrame + 8 : Nat) : Int)) ∧
    wEnt.S0.reg .rax = some (.lit 0) := by decide +kernel
theorem none_keeps : keeps entS wEnt.S0 = true := by decide +kernel

/-- The cell in range: EAX `1`, RDX the cell. -/
theorem some_leaf : wEnt.S2.reg .rsp = some (.ptr 0 ((shuntFrame + 8 : Nat) : Int)) ∧
    wEnt.S2.reg .rax = some (.lit 1) ∧ wEnt.S2.reg .rdx = some cellS := by decide +kernel
theorem some_keeps : keeps entS wEnt.S2 = true := by decide +kernel

/-- The cell in range writes the frame and `start`. -/
theorem some_writes : ∀ w ∈ wEnt.S2.mem, (w.r = 0 ∧ w.off + w.n ≤ 224) ∨ (w.r = 1 ∧ w.off = 16 ∧ w.n = 4) := by
  decide +kernel

/-- The cell in range: `start + 1` stored. -/
theorem some_start : ∀ i < 4, findWrite 1 (16 + i) wEnt.S2.mem = some (startNext, i) := by decide +kernel

/-- The call of `ExecError::new`: RSP the frame's base, RDI the error at `16`, RCX the fault at
`120`, RSI and EDX the program and the pc, RBX the residual's pointer, RBP and R13 the entry's. -/
theorem call_leaf : wEnt.S1.reg .rsp = some (.ptr 0 0) ∧ wEnt.S1.reg .rdi = some (.ptr 0 16) ∧
    wEnt.S1.reg .rcx = some (.ptr 0 120) ∧ wEnt.S1.reg .rsi = some (.load 3 0 8) ∧
    wEnt.S1.reg .rdx = some (.load 3 8 4) ∧ wEnt.S1.reg .rbx = some (.load 1 24 8) ∧
    wEnt.S1.reg .rbp = some (.reg .rbp) ∧ wEnt.S1.reg .r13 = some (.reg .r13) := by decide +kernel

/-- The call writes the frame and `start`. -/
theorem call_writes : ∀ w ∈ wEnt.S1.mem, (w.r = 0 ∧ w.off + w.n ≤ 224) ∨ (w.r = 1 ∧ w.off = 16 ∧ w.n = 4) := by
  decide +kernel

/-- Before the call: `start + 1` stored. -/
theorem call_start : ∀ i < 4, findWrite 1 (16 + i) wEnt.S1.mem = some (startNext, i) := by decide +kernel

/-- Before the call: the fault's tag `6` at `120`. -/
theorem call_tag : ∀ i < 4, findWrite 0 (120 + i) wEnt.S1.mem = some (.lit 6, i) := by decide +kernel

/-- Before the call: RBX, R12, R14, R15 pushed at `192`, `200`, `208`, `216`. -/
theorem call_pushes :
    (∀ i < 8, findWrite 0 (192 + i) wEnt.S1.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 0 (200 + i) wEnt.S1.mem = some (.reg .r12, i)) ∧
    (∀ i < 8, findWrite 0 (208 + i) wEnt.S1.mem = some (.reg .r14, i)) ∧
    (∀ i < 8, findWrite 0 (216 + i) wEnt.S1.mem = some (.reg .r15, i)) := by decide +kernel

/-- The error copied: region `1`'s 104 bytes the frame's from `16`, EAX `0`, the pushed registers
popped, RBP and R13 kept. -/
theorem copy_leaf : copiesAt wRet.S1.mem 1 0 104 16 = true ∧
    wRet.S1.reg .rsp = some (.ptr 0 ((shuntFrame + 8 : Nat) : Int)) ∧
    wRet.S1.reg .rax = some (.lit 0) ∧ wRet.S1.reg .rbx = some (.load 0 192 8) ∧
    wRet.S1.reg .r12 = some (.load 0 200 8) ∧ wRet.S1.reg .r14 = some (.load 0 208 8) ∧
    wRet.S1.reg .r15 = some (.load 0 216 8) ∧ wRet.S1.reg .rbp = some (.reg .rbp) ∧
    wRet.S1.reg .r13 = some (.reg .r13) := by decide +kernel

/-- The copy writes only the residual's 104 bytes. -/
theorem copy_writes : ∀ w ∈ wRet.S1.mem, w.r = 1 ∧ w.off + w.n ≤ 104 := by decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.ShuntNext
