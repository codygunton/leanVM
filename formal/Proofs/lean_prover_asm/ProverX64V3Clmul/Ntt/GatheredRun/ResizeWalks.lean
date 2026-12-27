module

public import ProverX64V3Clmul.Ntt.GatheredRun.Walks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the walks of the resize of its lines

`Vec::resize` appends zeroed lines. `memset` zeroes the new lines but the last; two stores zero the last one.

- `wC`, from the return of `do_reserve_and_handle` (1608) to 52.
- `wD`, from 52. Its leaves are 71, for one line to add, and the call of `memset`, which returns to 65.
- `wE`, from 65 to 71: the last line's address and index. It has no access to memory.
- `wF`, from 71 to 87: the last line zeroed, the new length in the cell.

Region `0` is the frame, region `1` the cell. Region `2` is the GOT slot of `memset` in `wD`, and the last line, 32-byte
aligned, in `wF`.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The jumps of the resize, each with its target. -/
def jtZ : List (Nat × Nat) := [(58, 71), (80, 83), (1610, 52)]

/-- The state at the return of `do_reserve_and_handle`. -/
def sC : SState := initRo [0, 1] [520, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 152 8, 1, 0)]

/-- The state at 52: RCX the cell. -/
def sD : SState := initRo [1, 2] [520, 40, 8] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)] [(gotLabel "memset", 2)]

/-- The state at `memset`'s return. -/
def sE : SState := initRo [] []

/-- The state at 71: RDI the last line. -/
def sF : SState := initRo [0] [520, 40, 64] [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0)] [] [alignFactAt 2 0 32]
  [(.load 0 152 8, 1, 0)]

sym_walk wC := run ProverX64V3Clmul.Ntt.RunClosure0.code jtZ [52] 1608 sC

sym_walk wD := run ProverX64V3Clmul.Ntt.RunClosure0.code jtZ [71] 52 sD

sym_walk wE := run ProverX64V3Clmul.Ntt.RunClosure0.code jtZ [71] 65 sE

sym_walk wF := run ProverX64V3Clmul.Ntt.RunClosure0.code jtZ [87] 71 sF

/-- The first new line: the buffer and `64 * len`. -/
def newS : Sym := .bin .add .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .r12) (.lit 6))

/-- `memset`'s length: 64 bytes for each new line but the last. -/
def zeroS : Sym := .bin .shl .W64 (.bin .add .W64 (.un .not .W64 (.reg .r14)) (.reg .rbx)) (.lit 6)

/-- The last line after `memset`: the end of the lines, less 64. -/
def lastS : Sym :=
  .bin .add .W64 (.lit 18446744073709551552)
    (.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.reg .r12) (.reg .r15)) (.lit 6)) (.reg .rbp))

/-- The last line's index, after `memset`. -/
def lastIx : Sym := .bin .sub .W64 (.bin .add .W64 (.reg .r15) (.reg .r12)) (.lit 1)

/-- The new length. -/
def incS : Sym := .bin .add .W64 (.reg .r12) (.lit 1)

end

public section

theorem wC_regs : wC.S0.reg .rsp = some (.ptr 0 8) ∧ wC.S0.reg .rcx = some (.load 0 152 8) ∧
    wC.S0.reg .r12 = some (.load 1 24 8) ∧ wC.S0.reg .rbx = some (.reg .rbx) ∧ wC.S0.reg .r13 = some (.reg .r13) ∧
    wC.S0.reg .r14 = some (.reg .r14) ∧ wC.S0.reg .r15 = some (.reg .r15) ∧
    ProverX64V3Clmul.Trace.writesIn [] wC.S0 = true := by
  decide +kernel

/-- One line to add. -/
theorem wD_one : wD.S0.reg .rsp = some (.ptr 0 8) ∧ wD.S0.reg .rdi = some newS ∧
    wD.S0.reg .r12 = some (.reg .r12) ∧ wD.S0.reg .r13 = some (.reg .r13) ∧
    ProverX64V3Clmul.Trace.writesIn [] wD.S0 = true := by
  decide +kernel

/-- At the call of `memset`. -/
theorem wD_call : wD.S1.reg .rsp = some (.ptr 0 0) ∧ wD.S1.reg .rdi = some newS ∧ wD.S1.reg .rdx = some zeroS ∧
    wD.S1.reg .rbp = some (.load 1 16 8) ∧ wD.S1.reg .r12 = some (.reg .r12) ∧ wD.S1.reg .r13 = some (.reg .r13) ∧
    wD.S1.reg .r15 = some (.reg .r15) ∧ ProverX64V3Clmul.Trace.writesIn [0] wD.S1 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 0 520 [(0, 8)] wD.S1.mem = true := by
  decide +kernel

theorem wE_regs : wE.S0.reg .rsp = some (.reg .rsp) ∧ wE.S0.reg .rdi = some lastS ∧ wE.S0.reg .r12 = some lastIx ∧
    wE.S0.reg .r13 = some (.reg .r13) ∧ ProverX64V3Clmul.Trace.writesIn [] wE.S0 = true := by
  decide +kernel

/-- At 87. -/
theorem wF_regs : wF.S0.reg .rsp = some (.ptr 0 8) ∧ wF.S0.reg .rbx = some (.bin .shl .W64 incS (.lit 3)) ∧
    wF.S0.reg .rsi = some (.reg .r13) ∧ wF.S0.reg .r15 = some (.load 0 32 8) ∧
    wF.S0.reg .r12 = some (.load 0 168 8) ∧ ProverX64V3Clmul.Trace.writesIn [1, 2] wF.S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(24, 32)] wF.S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 24 8 incS wF.S0.mem = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.GatheredRun
