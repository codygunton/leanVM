module

public import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverX64V3Clmul.Trace.Common
public import ProverX64V3Clmul.Runtime.Publish
public import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Bridge.ProverAsm.Statement.Runtime.Pool
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the walks to its borrow of `SCRATCH`

The closure pushes six registers and takes 456 bytes. Region `0` is this frame, the word below it for a call's return
address, and the closure's own return address: 520 bytes, the entry's RSP at offset 512, the body's at 8.

- `w0`, from the entry to the call of `__tls_get_addr` (it returns to directive 20). Regions `1`, `2` are the
  environment and the pass, both read-only.
- `w20`, from that return. Region `1` is the worker's `SCRATCH` cell, read-only. Its leaves are: the destroyed state's
  panic (1599), the call of `register` (it returns to 1593), the panic of a cell in use (1596), and the borrow (27).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The jumps before the borrow, each with its target. -/
def jt : List (Nat × Nat) := [(24, 1586), (26, 1596), (1588, 1599), (1595, 27)]

/-- The entry's state. -/
def s0 : SState := initRo [1, 2] [520, 32, 193] [(.rsp, .ptr 0 512), (.rdi, .ptr 1 0)] [] [] [(.load 1 0 8, 2, 0)]

/-- The address that the code gives the cell: `__tls_get_addr`'s result and the offset of `SCRATCH`. -/
def cellS : Sym := .bin .add .W64 (.reg .rax) (.label scratchDtpoffLabel)

/-- The state byte's address, as the code writes it. -/
def cellS32 : Sym := .bin .add .W64 (.reg .rax) (.bin .add .W64 (.label scratchDtpoffLabel) (.lit 32))

/-- The state after `__tls_get_addr`'s return. -/
def s20 : SState := initRo [1] [520, 40] [(.rsp, .ptr 0 8)] [] [] [(cellS, 1, 0), (cellS32, 1, 32)]

sym_walk w0 := run ProverX64V3Clmul.Ntt.RunClosure0.code jt [27, 1596, 1599] 0 s0

sym_walk w20 := run ProverX64V3Clmul.Ntt.RunClosure0.code jt [27, 1596, 1599] 20 s20

/-- What the prologue leaves in the frame, by offset: the claim's start, the word with the window's address, the claim's
stop, the window's record, and the pushed registers. -/
def proSyms : List (Nat × Sym) :=
  [(64, .reg .rsi), (200, .load 1 24 8), (216, .reg .rdx), (224, .load 1 8 8), (464, .reg .rbx), (472, .reg .r12),
    (480, .reg .r13), (488, .reg .r14), (496, .reg .r15), (504, .reg .rbp)]

theorem w0_regs : w0.S0.reg .rsp = some (.ptr 0 0) ∧ w0.S0.reg .rdi = some (.label scratchTlsIndexLabel) ∧
    w0.S0.reg .r15 = some (.load 1 0 8) ∧ w0.S0.reg .r12 = some (.load 1 16 8) ∧
    w0.S0.reg .r13 = some (.bin .add .W64 (.load 2 160 8) (.load 2 168 8)) ∧
    ProverX64V3Clmul.Trace.writesIn [0] w0.S0 = true := by
  decide +kernel

theorem w0_writes : proSyms.all (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 w0.S0.mem) = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 0 520 [(0, 512)] w0.S0.mem = true := by
  decide +kernel

/-- At the call of `register`: RDI and RBX the cell. -/
theorem w20_register : w20.S1.reg .rsp = some (.ptr 0 0) ∧ w20.S1.reg .rdi = some cellS ∧
    w20.S1.reg .rbx = some cellS ∧ w20.S1.reg .r15 = some (.reg .r15) ∧ w20.S1.reg .r12 = some (.reg .r12) ∧
    w20.S1.reg .r13 = some (.reg .r13) ∧ ProverX64V3Clmul.Trace.writesIn [0] w20.S1 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 0 520 [(0, 8), (152, 160)] w20.S1.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 152 8 cellS w20.S1.mem = true := by
  decide +kernel

/-- At the borrow: RBX the cell. -/
theorem w20_borrow : w20.S2.reg .rsp = some (.ptr 0 8) ∧ w20.S2.reg .rbx = some cellS ∧
    w20.S2.reg .r15 = some (.reg .r15) ∧ w20.S2.reg .r12 = some (.reg .r12) ∧
    w20.S2.reg .r13 = some (.reg .r13) ∧ ProverX64V3Clmul.Trace.writesIn [0] w20.S2 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 0 520 [(0, 8), (152, 160)] w20.S2.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 152 8 cellS w20.S2.mem = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.GatheredRun
