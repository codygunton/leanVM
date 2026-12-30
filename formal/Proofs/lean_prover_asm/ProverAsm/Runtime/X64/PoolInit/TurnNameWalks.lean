module

public import ProverAsm.Runtime.X64.PoolInit.TurnRun
public import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.TurnRun

/-!
# The walks of the thread's name and of the spawn hooks (x86-64)

Region `0` the closure's frame:

- `wU1`: the loop's head to `format_inner`'s call, the name's template and its argument, the thread's number;
- `wU2`: from its return, the name at `224`; region `1` is `MIN`: to `153` if it holds `0`, else to `231`;
- `wH0`, `wH1`: from `Thread::new`'s return, region `1` this thread's `SPAWN_HOOKS`, with no hook: its state byte is `0`, to
  `SpawnHooks::drop`'s call, or `1`, to `register`'s call; `wH2`: from there to `SpawnHooks::drop`'s call;
- `wH3`: from `SpawnHooks::drop`'s return to `339`.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- The loop's head. -/
def turnHeadS : SState := init [744] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)]

/-- After `format_inner`: the number (`var 0`) at `48`, the name (capacity, address, length: `var 1` to `3`) at `224`,
`MIN` (`var 4`). -/
def namedS : SState :=
  (((((init [744, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)] [(spawnMinLabel, 1)]).withKnownBytes 0 48 8
    (.var 0)).withKnownBytes 0 224 8 (.var 1)).withKnownBytes 0 232 8 (.var 2)).withKnownBytes 0 240 8
    (.var 3)).withKnownBytes 1 0 8 (.var 4)

/-- After `Thread::new`: the address of `SPAWN_HOOKS` at `160`, no hook, the state byte `b`. -/
def hookS (b : Nat) : SState :=
  (((init [744, 16] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)]).withKnownBytes 0 160 8 (.ptr 1 0)).withKnownBytes 1 0 8
    (.lit 0)).withKnownBytes 1 8 1 (.lit b)

/-- After `register`. -/
def regdS : SState :=
  (init [744, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 0 248)]).withKnownBytes 1 0 8 (.lit 0)

/-- After `SpawnHooks::drop`: its list still empty. -/
def droppedS : SState :=
  (init [744] [(.rsp, .ptr 0 8), (.r13, .lit 0), (.r14, .ptr 0 248)]).withKnownBytes 0 248 8 (.lit 0)

sym_walk wU1 := run code jumpTargets [] 126 turnHeadS
sym_walk wU2 := run code jumpTargets [153, 231] 138 namedS
sym_walk wH0 := run code jumpTargets [] 244 (hookS 0)
sym_walk wH1 := run code jumpTargets [] 244 (hookS 1)
sym_walk wH2 := run code jumpTargets [] 610 regdS
sym_walk wH3 := run code jumpTargets [339] 270 droppedS

/-- `<usize as Display>::fmt`. -/
def usizeFmtLabel : Label := "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"

end

public section

theorem wU1_ok : statesOk [] [] [wU1.S0] = true := by decide +kernel
theorem wU1_regs : wU1.S0.reg .rsp = some (.ptr 0 0) ∧ wU1.S0.reg .rdi = some (.ptr 0 224) ∧
    wU1.S0.reg .rsi = some (.label poolNameTemplateLabel) ∧ wU1.S0.reg .rdx = some (.ptr 0 248) ∧
    wU1.S0.reg .r14 = some (.ptr 0 248) ∧ wU1.S0.reg .r13 = some (.reg .r13) := by decide +kernel
theorem wU1_words : ∀ x ∈ [(48, Sym.reg .r13), (248, .ptr 0 48), (256, .label usizeFmtLabel)], ∀ j < 8,
    findWrite 0 (x.1 + j) wU1.S0.mem = some (x.2, j) := by decide +kernel

theorem wU2_ok : statesOk [8] [] [wU2.S0, wU2.S1] = true := by decide +kernel
theorem wU2_regs : (wU2.S0.reg .rsp = some (.ptr 0 8) ∧ wU2.S0.reg .r14 = some (.ptr 0 248) ∧
      wU2.S0.reg .r13 = some (.reg .r13)) ∧
    (wU2.S1.reg .rsp = some (.ptr 0 8) ∧ wU2.S1.reg .r14 = some (.ptr 0 248) ∧
      wU2.S1.reg .r13 = some (.reg .r13) ∧ wU2.S1.reg .r8 = some (.bin .sub .W64 (.var 4) (.lit 1))) := by
  decide +kernel
theorem wU2_words : ∀ S ∈ [wU2.S0, wU2.S1], ∀ x ∈ [(184, Sym.var 0), (656, .var 1), (664, .var 2), (672, .var 3)],
    ∀ j < 8, findWrite 0 (x.1 + j) S.mem = some (x.2, j) := by decide +kernel

/-- `MIN` is as it was. -/
theorem wU2_min : ∀ S ∈ [wU2.S0, wU2.S1], ∀ j < 8, findWrite 1 (0 + j) S.mem = none := by decide +kernel

theorem wH0_ok : statesOk [16] [168, 184] [wH0.S0] = true := by decide +kernel
theorem wH0_regs : wH0.S0.reg .rsp = some (.ptr 0 0) ∧ wH0.S0.reg .rdi = some (.ptr 0 248) ∧
    wH0.S0.reg .r13 = some (.lit 0) ∧ wH0.S0.reg .r14 = some (.ptr 0 248) ∧ wH0.S0.reg .r15 = some (.reg .rax) ∧
    wH0.S0.reg .rbp = some (.reg .rbp) := by decide +kernel
theorem wH0_words : ∀ x ∈ [(24, Sym.reg .rax), (176, .reg .r13), (248, .lit 0)], ∀ j < 8,
    findWrite 0 (x.1 + j) wH0.S0.mem = some (x.2, j) := by decide +kernel
theorem wH0_hook : (∀ j < 8, findWrite 1 (0 + j) wH0.S0.mem = some (.lit 0, j)) ∧
    ∀ j < 1, findWrite 1 (8 + j) wH0.S0.mem = none := by decide +kernel

theorem wH1_ok : statesOk [16] [168, 184] [wH1.S0] = true := by decide +kernel
theorem wH1_regs : wH1.S0.reg .rsp = some (.ptr 0 0) ∧ wH1.S0.reg .rbx = some (.ptr 1 0) ∧
    wH1.S0.reg .r13 = some (.reg .r13) ∧ wH1.S0.reg .r14 = some (.ptr 0 248) ∧
    wH1.S0.reg .r15 = some (.reg .rax) ∧ wH1.S0.reg .rbp = some (.reg .rbp) := by decide +kernel
theorem wH1_word : ∀ j < 8, findWrite 0 (24 + j) wH1.S0.mem = some (.reg .rax, j) := by decide +kernel
theorem wH1_hook : (∀ j < 8, findWrite 1 (0 + j) wH1.S0.mem = none) ∧
    ∀ j < 1, findWrite 1 (8 + j) wH1.S0.mem = none := by decide +kernel

theorem wH2_ok : statesOk [16] [24, 168, 184] [wH2.S0] = true := by decide +kernel
theorem wH2_regs : wH2.S0.reg .rsp = some (.ptr 0 0) ∧ wH2.S0.reg .rdi = some (.ptr 0 248) ∧
    wH2.S0.reg .r13 = some (.lit 0) ∧ wH2.S0.reg .r14 = some (.ptr 0 248) ∧ wH2.S0.reg .r15 = some (.reg .r15) ∧
    wH2.S0.reg .rbp = some (.reg .rbp) := by decide +kernel
theorem wH2_words : ∀ x ∈ [(176, Sym.reg .r13), (248, .lit 0)], ∀ j < 8,
    findWrite 0 (x.1 + j) wH2.S0.mem = some (x.2, j) := by decide +kernel
theorem wH2_hook : (∀ j < 8, findWrite 1 (0 + j) wH2.S0.mem = some (.lit 0, j)) ∧
    ∀ j < 1, findWrite 1 (8 + j) wH2.S0.mem = some (.lit 0, j) := by decide +kernel

theorem wH3_ok : statesOk [] [24, 168, 176, 184] [wH3.S0] = true := by decide +kernel
theorem wH3_regs : wH3.S0.reg .rsp = some (.ptr 0 8) ∧ wH3.S0.reg .rbx = some (.lit 8) ∧
    wH3.S0.reg .r14 = some (.ptr 0 248) ∧ wH3.S0.reg .r15 = some (.reg .r15) ∧
    wH3.S0.reg .rbp = some (.reg .rbp) := by decide +kernel

end

end ProverAsm.Runtime.X64.PoolInit
