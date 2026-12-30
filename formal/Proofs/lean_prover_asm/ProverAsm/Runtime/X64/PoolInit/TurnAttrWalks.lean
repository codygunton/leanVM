module

public import ProverAsm.Runtime.X64.PoolInit.External
public import ProverAsm.Runtime.X64.PoolInit.TurnRun
public import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.External
public meta import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.TurnRun

/-!
# The walks from `pthread_attr_init`'s return to `pthread_create`'s call (x86-64)

Region `0` the closure's frame. `DLSYM` is std's cell for `__pthread_get_minstack`'s address.

- `tA1` (`443`): the result tested, `DLSYM` read; `tA2` (`595`): to `dlsym`'s call; `tA3` (`599`): its answer kept in `DLSYM`;
- `tA4` (`453`): the call of `__pthread_get_minstack`; `tA5` (`456`): its answer; so at `461` RCX is the least size `g`;
- `tA6` (`461`): `pthread_attr_setstacksize` of the greater of `g` and the size kept in the frame (`maxS`);
- `tA7` (`469`): done, or `sysconf` for the page size; `tA8` (`476`): asked again for the rounded size (`roundS`); `tA9` (`482`);
- `tA10` (`484`): to `pthread_create`'s call; `s646`, `s657`: the assertions of the failures.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.Spawn (threadStartLabel)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

def a1S : SState :=
  (init [744, 8] [(.rsp, .ptr 0 8), (.rax, .var 0)] [(minStackDlsymLabel, 1)]).withKnownBytes 1 0 8 (.var 1)
/-- A call through `l`'s GOT slot, region `1`, with the registers `ks`. -/
def slotS (l : Label) (ks : List (Reg64 × Sym)) : SState :=
  (initRo [1] [744, 8] ((.rsp, .ptr 0 8) :: ks) [(gotLabel l, 1)]).withKnownBytes 1 0 8 (.label l)
def a3S : SState := init [744, 8] [(.rsp, .ptr 0 8), (.rax, .var 0)] [(minStackDlsymLabel, 1)]
def raxS : SState := init [744] [(.rsp, .ptr 0 8), (.rax, .var 0)]
def a6S : SState := (slotS "pthread_attr_setstacksize" [(.rcx, .var 0)]).withKnownBytes 0 168 8 (.var 1)

/-- The greater of two sizes, as the code computes it. -/
def maxS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.var 0) (.var 1))) (.not (.cmp .eq .W64 (.var 0) (.var 1)))) (.var 0) (.var 1)
/-- The size `var 1` rounded up with `sysconf`'s answer `var 0`. -/
def roundS : Sym :=
  .bin .and .W64 (.bin .sub .W64 (.bin .add .W64 (.var 0) (.var 1)) (.lit 1)) (.un .neg .W64 (.var 0))

sym_walk tA1 := run code jumpTargets [646, 453, 461, 595] 443 a1S
sym_walk tA2 := run code jumpTargets [] 595 (slotS "dlsym" [])
sym_walk tA3 := run code jumpTargets [453, 461] 599 a3S
sym_walk tA4 := run code jumpTargets [] 453 raxS
sym_walk tA5 := run code jumpTargets [461] 456 raxS
sym_walk tA6 := run code jumpTargets [] 461 a6S
sym_walk tA7 := run code jumpTargets [484, 657] 469 (slotS "sysconf" [(.rax, .var 0)])
sym_walk tA8 := run code jumpTargets [] 476 (slotS "pthread_attr_setstacksize" [(.rax, .var 0), (.rbp, .var 1),
  (.r15, .ptr 0 248)])
sym_walk tA9 := run code jumpTargets [484, 700] 482 raxS
sym_walk tA10 := run code jumpTargets [] 484 (slotS "pthread_create" [(.r15, .ptr 0 248)])
sym_walk s646 := run code jumpTargets [] 646 stopS
sym_walk s657 := run code jumpTargets [] 657 stopS

/-- The frame's words that this stretch leaves alone: the `Thread`'s address, the stack size, the attributes. -/
def attrOs : List Nat := [24, 168, 248, 256, 264, 272, 280, 288, 296]

/-- The registers that this stretch leaves alone. -/
def attrRegs : List Reg64 := [.r12, .r14, .rbx]

end

public section

theorem tA1_ok : statesOk [8] attrOs [tA1.S0, tA1.S1, tA1.S2, tA1.S2] = true := by decide +kernel
theorem tA1_keep : ∀ S ∈ [tA1.S0, tA1.S1, tA1.S2, tA1.S2], ∀ r ∈ attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA1_r13 : ∀ S ∈ [tA1.S1, tA1.S2, tA1.S2], S.reg .r13 = some (.reg .rbp) ∧ S.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem tA1_regs : tA1.S0.reg .rsp = some (.ptr 0 8) ∧ tA1.S1.reg .rcx = some (.lit 16384) ∧
    tA1.S2.reg .rax = some (.var 1) := by decide +kernel
theorem tA1_dl : ∀ S ∈ [tA1.S0, tA1.S1, tA1.S2, tA1.S2], ∀ j < 8, findWrite 1 (0 + j) S.mem = none := by decide +kernel

theorem tA2_ok : statesOk [] attrOs [tA2.S0] = true := by decide +kernel
theorem tA2_keep : ∀ S ∈ [tA2.S0], ∀ r ∈ .r13 :: attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA2_regs : tA2.S0.reg .rsp = some (.ptr 0 0) ∧ tA2.S0.reg .rdi = some (.lit 0) ∧
    tA2.S0.reg .rsi = some (.label minStackNameLabel) := by decide +kernel

theorem tA3_ok : statesOk [8] attrOs [tA3.S0, tA3.S0] = true := by decide +kernel
theorem tA3_keep : ∀ S ∈ [tA3.S0, tA3.S0], ∀ r ∈ .r13 :: attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA3_regs : tA3.S0.reg .rsp = some (.ptr 0 8) ∧ tA3.S0.reg .rax = some (.var 0) ∧
    tA3.S0.reg .rsp = some (.ptr 0 8) ∧ tA3.S0.reg .rcx = some (.lit 16384) := by decide +kernel
theorem tA3_dl : ∀ S ∈ [tA3.S0, tA3.S0], ∀ j < 8, findWrite 1 (0 + j) S.mem = some (.var 0, j) := by decide +kernel

theorem tA4_ok : statesOk [] attrOs [tA4.S0] = true := by decide +kernel
theorem tA4_keep : ∀ S ∈ [tA4.S0], ∀ r ∈ .r13 :: attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA4_rsp : tA4.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem tA5_ok : statesOk [] attrOs [tA5.S0] = true := by decide +kernel
theorem tA5_keep : ∀ S ∈ [tA5.S0], ∀ r ∈ .r13 :: attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA5_regs : tA5.S0.reg .rsp = some (.ptr 0 8) ∧ tA5.S0.reg .rcx = some (.var 0) := by decide +kernel

theorem tA6_ok : statesOk [] attrOs [tA6.S0] = true := by decide +kernel
theorem tA6_keep : ∀ S ∈ [tA6.S0], ∀ r ∈ .r13 :: attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA6_regs : tA6.S0.reg .rsp = some (.ptr 0 0) ∧ tA6.S0.reg .rdi = some (.ptr 0 248) ∧
    tA6.S0.reg .rsi = some maxS ∧ tA6.S0.reg .rbp = some maxS ∧ tA6.S0.reg .r15 = some (.ptr 0 248) := by decide +kernel

theorem tA7_ok : statesOk [] attrOs [tA7.S0, tA7.S1, tA7.S2] = true := by decide +kernel
theorem tA7_keep : ∀ S ∈ [tA7.S0, tA7.S1, tA7.S2], ∀ r ∈ .r13 :: attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA7_regs : (tA7.S0.reg .rsp = some (.ptr 0 8) ∧ tA7.S0.reg .r15 = some (.reg .r15)) ∧
    tA7.S1.reg .rsp = some (.ptr 0 8) ∧ tA7.S2.reg .rsp = some (.ptr 0 0) ∧ tA7.S2.reg .rdi = some (.lit 30) ∧
    tA7.S2.reg .r15 = some (.reg .r15) ∧ tA7.S2.reg .rbp = some (.reg .rbp) := by decide +kernel

theorem tA8_ok : statesOk [] attrOs [tA8.S0] = true := by decide +kernel
theorem tA8_keep : ∀ S ∈ [tA8.S0], ∀ r ∈ .r13 :: attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA8_regs : tA8.S0.reg .rsp = some (.ptr 0 0) ∧ tA8.S0.reg .rdi = some (.ptr 0 248) ∧
    tA8.S0.reg .rsi = some roundS ∧ tA8.S0.reg .r15 = some (.ptr 0 248) := by decide +kernel

theorem tA9_ok : statesOk [] attrOs [tA9.S0, tA9.S0] = true := by decide +kernel
theorem tA9_keep : ∀ S ∈ [tA9.S0, tA9.S0], ∀ r ∈ .r13 :: attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA9_regs : tA9.S0.reg .rsp = some (.ptr 0 8) ∧ tA9.S0.reg .rsp = some (.ptr 0 8) ∧
    tA9.S0.reg .r15 = some (.reg .r15) := by decide +kernel

theorem tA10_ok : statesOk [] attrOs [tA10.S0] = true := by decide +kernel
theorem tA10_keep : ∀ S ∈ [tA10.S0], ∀ r ∈ .r13 :: attrRegs, S.reg r = some (.reg r) := by decide +kernel
theorem tA10_regs : tA10.S0.reg .rsp = some (.ptr 0 0) ∧ tA10.S0.reg .rdi = some (.ptr 0 32) ∧
    tA10.S0.reg .rsi = some (.ptr 0 248) ∧ tA10.S0.reg .rdx = some (.label threadStartLabel) ∧
    tA10.S0.reg .rcx = some (.reg .r12) ∧ tA10.S0.reg .r15 = some (.ptr 0 248) := by decide +kernel

end

end ProverAsm.Runtime.X64.PoolInit
